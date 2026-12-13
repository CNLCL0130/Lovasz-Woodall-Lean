"""Verify the Lovász–Woodall source snapshot and Lean declarations."""
import argparse
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
TARGETS = {'LW.' + name for name in (
    'remaining_verified', 'structure_verified', 'short_verified',
    'endpoint_verified', 'kawarabayashi_verified', 'main_verified',
    'direct_verified', 'result_verified', 'Paper.main',
    'Paper.kawarabayashi', 'Paper.lovasz_woodall')}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sha(blob):
    return hashlib.sha256(blob).hexdigest()


def sources():
    status = json.loads((ROOT / 'verification/verification-status.json').read_text())
    require(sha((ROOT / 'manuscript/paper.tex').read_bytes()) ==
            status['manuscript_sha256'], 'TeX snapshot mismatch')
    expected = status['original_module_sha256']
    files = sorted((ROOT / 'LovaszWoodall').glob('*.lean'))
    require(len(files) == 100 and set(expected) == {f.name for f in files},
            'Unexpected module list')
    for f in files:
        raw = re.sub(rb'^import LovaszWoodall\.', b'import ', f.read_bytes(), flags=re.M)
        require(sha(raw) == expected[f.name], f'Original source mismatch in {f.name}')
    entry = ROOT / 'LovaszWoodall.lean'
    seen = set()

    def visit(f):
        if f in seen:
            return
        seen.add(f)
        source = f.read_text(encoding='utf8')
        require(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern|partial)\b', source), f'Forbidden token in {f.name}')
        for name in re.findall(r'^import (\S+)', source, flags=re.M):
            if name != 'Std':
                require(name.startswith('LovaszWoodall.'), f'Unexpected import {name}')
                visit(ROOT / (name.replace('.', '/') + '.lean'))
    visit(entry)
    require(set(files + [entry]) == seen, 'Not all proof files are reachable')
    print('PASS 100 original sources, manuscript hash and root import coverage')


def audit(log):
    for line in ['Build completed successfully.', 'All exact types and axiom checks passed.', 'Lean kernel replay passed.']:
        require(line in log, 'Missing ' + line)
    require(not re.search(r'PANIC|uncaught exception|sorryAx|^error:', log, re.M),
            'Unexpected diagnostic')
    audited = {}
    for name, deps in re.findall(r'^PASS (LW\.\S+) \[([^\]]*)\]', log, re.M):
        used = {a.strip() for a in deps.split(',') if a.strip()}
        require(used <= ALLOWED, f'Unexpected dependency in {name}')
        audited[name] = sorted(used)
    require(TARGETS <= audited.keys(), 'Missing theorem audit')
    require(TARGETS <= set(re.findall(r'^Replayed (LW\.\S+)', log, re.M)),
            'Missing replayed target')
    return audited


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-only', action='store_true')
    args = parser.parse_args()
    sources()
    if args.source_only:
        return
    out = ROOT / '.verification'
    out.mkdir(exist_ok=True)
    status = out / 'verification-status.json'
    status.write_text('{"result":"INCOMPLETE"}\n')
    log = out / 'verification.log'
    with log.open('w', encoding='utf8') as stream:
        for command in (['lean', '--version'], ['lake', 'build'],
                        ['lake', 'env', 'lean', 'scripts/Verify.lean'],
                        ['lake', 'env', 'lean', '--run', 'scripts/ReplayCheck.lean']):
            print('$', *command, flush=True)
            with subprocess.Popen(command, cwd=ROOT, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True,
                                  encoding='utf8') as proc:
                for line in proc.stdout:
                    stream.write(line)
                    print(line, end='')
                require(proc.wait() == 0, 'Command failed: ' + ' '.join(command))
    results = audit(log.read_text(encoding='utf8'))
    status.write_text(json.dumps(dict(result='VERIFIED', audited=results,
        completed_utc=datetime.now(timezone.utc).isoformat()), indent=2) + '\n')
    print('PASS build, exact types, axiom dependencies and kernel replay')


if __name__ == '__main__':
    main()
