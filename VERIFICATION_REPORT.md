# Verification report

## Scope

This repository accompanies the manuscript *A cycle through a matching in a highly connected graph*. The public statements appear in [Paper.lean](LovaszWoodall/Paper.lean). The formalization uses a finite simple graph model and the matching size as the connectivity parameter. The [proof map](PAPER_LEAN_MAP.md) describes the strengthened reduction and the order in which the main statements are proved.

## Source provenance

The source archive is `LovaszWoodall_v4_Lean_verified(1).zip`, SHA-256 `cf9b951aeb58e489e3598ad9734a6643a0f6137291cb7d237b0844034cc6b909`. The manuscript source is the unchanged `v_4.tex` from this archive. The 16-page PDF was compiled from that source with Tectonic.

The original archive contains 100 proof modules and two verification programs. The proof modules now live in the LovaszWoodall directory. Only their local import lines were qualified with the library name. A new root file imports the public statements. The two verification programs now live in scripts and reference the new module paths. The package configuration uses a single Lean library. The source-only check reverses the import qualification, compares each original SHA-256 digest and checks that the root reaches the entire proof tree.

## Recorded checks

| Stage | Evidence |
| --- | --- |
| Original v4 package | [Status and module digests](verification/verification-status.json) and [combined verification, exact target and replay logs](verification/verification.log) |
| Publication tree | [Status and axiom dependencies](verification/publication-build-status.json) and [clean build, target checks and kernel replay](verification/publication-build.log) |

The local publication check uses the toolchain in [lean-toolchain](lean-toolchain). All project sources were rebuilt in an empty build directory. The original build and this reorganized build are separate checks. There is no Mathlib cache or project binary in the repository. Unused variable warnings are informational.

## Trust boundary

The audit checks the types of the five former inputs and both final targets without adding hypotheses. It also checks an expanded version of the corollary. Only `propext`, `Classical.choice` and `Quot.sound` are allowed in transitive theorem dependencies. The replay script imports Std into a fresh environment and replays safe declarations through the Lean kernel, excluding unsafe and partial compiler declarations as in Lean's replay API. It checks that the audited results occur in the replayed environment. These checks concern the formal statements and do not certify every sentence of the exposition.

## Reproduction

Run the commands in [README.md](README.md). The SHA-256 manifest covers every tracked file except itself. Each new run writes its own status and log under the ignored local directory `.verification/`. GitHub Actions uploads these results as the `lean-verification` artifact for that run.
