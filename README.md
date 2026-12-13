# Lean formalization of “A cycle through a matching in a highly connected graph”

This project formalizes the principal results of the manuscript by **Chengli Li, Feng Liu and Bo Ning** using Lean 4 and its standard library. It includes the [manuscript PDF](manuscript/paper.pdf) and the [LaTeX source snapshot](manuscript/paper.tex).

PDF SHA-256: `8e58ceaeef0921a9dde16a699c68a161c41a21a952f25399371e60df99c22a14`.

TeX SHA-256: `9b22d506e0a6f64df7d7b88d77efa569b95b81f0f1b90f823d3f51dc8aa52114`.

The repository contains **100 proof modules and one root library entry point**. See the [verification report](VERIFICATION_REPORT.md), [manuscript correspondence](PAPER_LEAN_MAP.md), [Chinese proof guide](proof-map.txt) and [integrity manifest](SHA256SUMS).

## Entry points

- [LovaszWoodall.lean](LovaszWoodall.lean) imports the complete library.
- [Paper.lean](LovaszWoodall/Paper.lean) gives the public statements with explicit $k$.
- [ReductionClosed.lean](LovaszWoodall/ReductionClosed.lean) assembles the proof and discharges the remaining inputs.
- [Verify.lean](scripts/Verify.lean) checks the exact theorem types, expands the corollary and audits the transitive axiom dependencies.

## Current verified layer

Let $G$ be a $k$-connected finite simple graph and let $M$ be a matching of size $k$, where $k \ge 1$. If $k$ is even or $G-M$ is connected, then $G$ has a cycle containing every edge of $M$.

The proof first finds a good cycle containing at least one matching edge. In an edge-maximal counterexample, an optimal good cycle must then omit exactly one edge. This reduction supplies the half-size bound needed for the final exchange argument. The direct proof of the corollary also gives the one-cycle branch of the covering theorem.

## Main theorem and manuscript map

| Manuscript | Lean declaration | Conclusion |
| --- | --- | --- |
| Theorem 1.2 | `LW.Paper.kawarabayashi` | One cycle or two vertex-disjoint cycles cover the matching. |
| Theorem 1.3 | `LW.Paper.main` | A good cycle using at least half the matching edges suffices for $k \ge 3$. |
| Corollary 1.4 and Conjecture 1.1 | `LW.Paper.lovasz_woodall` | A single cycle contains the entire matching for every $k \ge 1$. |

## Build

Install Lean through elan and use Python 3.10 or later. The pinned version is Lean 4.19.0. No Mathlib dependency or external proof certificate is required.

```sh
sha256sum -c SHA256SUMS
python scripts/verify.py --source-only
python scripts/verify.py
```

On systems where Python 3 is named `python3`, use that command instead. The full check writes a fresh log and status to `.verification/`. For a build alone, run `lake build`. The [workflow](.github/workflows/lean.yml) runs the checks on pushes and pull requests to main and on manual dispatch.

## Scope and trust

The source check compares all 100 modules against the archived hashes after reversing the module prefix on import lines. It also checks reachability from the root. The full audit allows only `propext`, `Classical.choice` and `Quot.sound`. The [replay script](scripts/ReplayCheck.lean) sends the safe declarations beyond Std through the Lean kernel again. The proof uses some strengthened or reorganized arguments. The [map](PAPER_LEAN_MAP.md) identifies these differences.
