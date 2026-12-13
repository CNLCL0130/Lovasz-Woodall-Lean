# Manuscript and Lean proof map

The numbering follows the [PDF](manuscript/paper.pdf). The table lists the proof components used for each argument. Some manuscript steps are split across several declarations or proved in a form specialized to their use.

| Paper | Source and role |
| --- | --- |
| Conjecture 1.1, Theorems 1.2 and 1.3, Corollary 1.4 | [Paper](LovaszWoodall/Paper.lean) gives all three public statements. |
| Section 2 | [ReductionClosed](LovaszWoodall/ReductionClosed.lean) gives the logical order of the proof. |
| Lemma 3.1 | [FanMap](LovaszWoodall/FanMap.lean) and [Saturate](LovaszWoodall/Saturate.lean) give the fan and saturation arguments. |
| Observation 3.2 | [Channels](LovaszWoodall/Channels.lean) lifts alternating paths. |
| Observation 3.3 | [Reroute](LovaszWoodall/Reroute.lean) controls the effect of a change of cycle. |
| Lemma 3.4 | [ExtraHop](LovaszWoodall/ExtraHop.lean) and [ExtraSecond](LovaszWoodall/ExtraSecond.lean) prove both hopping conclusions. |
| Lemma 3.5 | [Live](LovaszWoodall/Live.lean), [Pieces](LovaszWoodall/Pieces.lean) and [NoExtra](LovaszWoodall/NoExtra.lean) give the cut bounds and equality argument. |
| Observation 3.6 | [Adjust](LovaszWoodall/Adjust.lean) adjusts the end vertices of paths. |
| Lemma 4.1 | [Bad](LovaszWoodall/Bad.lean) proves complete multipartiteness. |
| Observation 4.2 | [Opposite](LovaszWoodall/Opposite.lean) selects opposite labels. [Run46](LovaszWoodall/Run46.lean) treats the later application. |
| Lemma 4.3 | [Singleton](LovaszWoodall/Singleton.lean), [Mates](LovaszWoodall/Mates.lean), [Bipartite](LovaszWoodall/Bipartite.lean) and [Mixed](LovaszWoodall/Mixed.lean) identify the two parts and exclude mixed outside components. |
| Lemma 4.4 | [Arc44](LovaszWoodall/Arc44.lean) and [Gain](LovaszWoodall/Gain.lean) contradict optimality. |
| Lemma 4.5 | [StructureClosed](LovaszWoodall/StructureClosed.lean) supplies the segment structure and endpoint balance. |
| Lemma 4.6 | [ShortClosed](LovaszWoodall/ShortClosed.lean) proves the exclusion of a shared neighbour using a shortest cycle. |
| Corollary 4.7 | [V4](LovaszWoodall/V4.lean) and [ShortClosed](LovaszWoodall/ShortClosed.lean) establish the bridge profile. |
| Lemmas 4.8 and 4.9 | [Switch](LovaszWoodall/Switch.lean), [Assembly](LovaszWoodall/Assembly.lean) and [FinalSplice](LovaszWoodall/FinalSplice.lean) handle the switch, local adjacency and splicing. |
| Final argument | [Completion](LovaszWoodall/Completion.lean) and [ReductionClosed](LovaszWoodall/ReductionClosed.lean) assemble the theorem. |

## Formal conventions and proof order

[LovaszWoodall](LovaszWoodall/LovaszWoodall.lean) represents the vertices by `Fin n`. Adjacency is symmetric and irreflexive. Matching edges are stored as ordered pairs, with both orientations recognized by `Same`. A cycle closes a simple path on at least three vertices. Connectivity after edge deletion keeps every vertex.

The reduction in `LW.positive_reduction` requires only one matching edge on an optimal good cycle. The proof in [FirstCycle](LovaszWoodall/FirstCycle.lean) supplies the starting cycle. The two-part argument uses a union of two parts to exclude the singleton case. The resulting lower bound allows `LW.direct_verified` to prove the corollary independently of Theorem 1.2. Theorem 1.2 then follows from its first disjunct. The project does not reproduce the historical proof of that theorem.
