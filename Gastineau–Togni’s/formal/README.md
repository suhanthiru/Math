# Lean proof of the packing theorem

Run `lake build` in this directory using Lean 4.24.0. With elan the local toolchain file selects the version. The project uses only the libraries shipped with Lean. It requires no network connection once this toolchain is installed.

## What to read first

[Network.lean](Network.lean) states the public theorems in `Network.Subcubic`. All twelve proofs are kernel checked for arbitrary finite inputs. The only axioms reported for them are `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Assertion |
|---|---|
| `minimum_packing` | A connected finite simple subcubic graph outside the exceptions has a packing. Its special edges have degree-three endpoints and their number is at most the number of blanks in **every** proper partial three-edge-coloring. |
| `prescribed_packing` | For each vertex, reserve a set of exactly three minus its degree many ordinary colors. If one unrestricted minimum coloring avoids them, a minimum packing with degree-three endpoints also avoids them. |
| `fixed_edges` | Given a proper coloring minimizing cost even when incidences in a set S are ignored, preserve all its colors on S in a minimum packing. Every edge sharing an endpoint with S is ordinary. |
| `bridge_packing` | With at least one bridge, take any minimum coloring and keep its colors on all bridges at once. The result protects all their endpoints, with no exception premise. |
| `root_packing` | For any one specified vertex of degree at most two, keep every special endpoint at distance at least two from it in an optimal packing. |
| `assigned_packing` | Delete a nonempty set of bridges and name at most one vertex of resulting degree at most two per component. In the original graph protect every cut end and avoid the closed neighborhoods of all named vertices simultaneously. |
| `specified_bridge` | Avoid both closed neighborhoods at one given bridge and the closed neighborhood at one end of each other bridge in the same optimal packing. No special edge meets any bridge. |
| `root_with_colors` | Simultaneously keep any feasible absent colors and avoid the closed neighborhood of a specified deficient vertex. |
| `fixed_with_roots` | For nonempty S as in `fixed_edges`, retain the given colors, protect the endpoints and avoid the closed neighborhood of one specified deficient vertex per component of the deletion. |
| `specified_with_colors` | Attain all the endpoint bounds of `specified_bridge` while keeping the colors on every bridge from any given minimum partial coloring. |
| `characterization` | Such a graph admits a packing if and only if it is isomorphic to neither exceptional graph. This includes the two negative cases. |
| `gastineau_togni` | The requested cubic specialization. The stronger theorem already allows degrees below three, so the cubic premise is redundant here. |

The records in [Catalogs](Network/Catalogs.lean) give lists without repeats containing every vertex and every edge. In [Subcubic](Network/Subcubic.lean), each vertex has a list of at most three incident edges. Each edge occurs at precisely two distinct vertices. No pair of distinct vertices supports two edges. `Connected` means that every inhabited set closed under adjacency contains all vertices. It also holds on the empty type, where the coloring conclusion is vacuous. `Isomorphic` gives a bijection preserving and reflecting adjacency from an explicit edge list. `P` and `T` are concrete graphs.

A color is an optional element of the three-element type `Hue`. An uncolored edge of a partial coloring is `none`, also used for the fourth color in a packing. `Optimal` compares counts over the full edge list. [Line](Network/Line.lean) uses walks of precisely k steps between distinct incident edges, and proves that the length bound is equivalent to excluding endpoint distances zero through two in the input. For a statement in Mathlib with the usual vertex and edge types, see the [optional interface](../interop/README.md).

## Proof map

1. [Conclusion](Network/Conclusion.lean) and [Induction](Network/Induction.lean) organize the smaller-graph proof. The auxiliary model allows inactive labels so contraction does not require changing the ambient types. [Subcubic](Network/Subcubic.lean), [PadGeometry](Network/PadGeometry.lean) and [PadPaint](Network/PadPaint.lean) add private leaves, prove that they preserve the relevant quantities, and transfer the conclusion back.
2. [Minimum](Network/Minimum.lean) treats the finite optimization problem. A list of defect indices is exact when no proper partial coloring can use that list with a redundant slot. [Alternating](Network/Alternating.lean), [Slide](Network/Slide.lean) and [Disjoint](Network/Disjoint.lean) derive the defect matching and disjoint alternating odd cycles. The triangle reductions and their projection and lifting are in `Contract` through `TriangleColor`, `Short` and the expansion files.
3. [Prepare](Network/Prepare.lean), `Exchange`, `Adjacent`, `Change`, `Switch` and [Spacing](Network/Spacing.lean) analyze the individual local moves. [Rank](Network/Rank.lean), [Layout](Network/Layout.lean) and [Distance](Network/Distance.lean) turn them into the rules for simultaneous selection and interpret all conflicts in the actual graph.
4. [Selection.Board.select](Selection/Finish.lean) handles an abstract family of cyclic orders. See [Base](Selection/Base.lean) for the exact hypothesis `Rules`. Ranks 2, 1, 0 mean X, Y, Z. `Clear` avoids marks. `Conflict` tests link interference in both directions and shared centers. `SetAside` identifies the dense pairs. `Orient` gives the common bipartition of two matchings. `Arrows` and `Fixed` handle distinct physical links and mutual choices. `Runs`, `Restrictions` and `Sparse` prove the alternatives and the induction by rank, including the two flanks of a forbidden edge. The graph proof establishes all these hypotheses.
5. `Duo`, `Free`, `Combine`, `Limit`, `Number`, `Word`, `Window` and `Polygon` reduce pairs of dense cycles to words. [Packing.Dense.classification](Packing/Orbits.lean) derives the short table from the inductive extension rule. [Certificates](Packing/Certificates.lean) checks the 16 representative rows, their chord variants, and every Tietze expansion.
6. [Shape](Network/Shape.lean) and the nearby chart files identify the actual graph represented by a word, including every internal chord. [Tests](Network/Tests.lean) verifies additional witnesses for all 578 anchored cases so application of the table does not depend on a symmetry computation outside Lean. [Actions](Network/Actions.lean), [TwoPort](Network/TwoPort.lean) and the embedding and lifting files prove the semantic correctness of each possible action. [Exceptions](Packing/Exceptions.lean) proves completeness of a search over the two named graphs and computes its negative results. [Obstruction](Network/Obstruction.lean) transfers those facts across isomorphisms.

7. [Reserved](Network/Reserved.lean) prescribes the absent colors. [Components](Network/Components.lean) proves the result component by component in networks where every component has a leaf. [Split](Network/Split.lean) replaces each edge in S by two pendant edges. [Cut](Network/Cut.lean) and [Fixed](Network/Fixed.lean) restore the edge colors and prove separation in the original graph, including paths that use edges of S. In `ProperAway` incidences of S are ignored. Every label of S can be colored arbitrarily, so its minimum cost equals the resistance of the graph with S deleted. [Bridges](Network/Bridges.lean) shows that ignoring any subset of bridges cannot decrease the cost, by reinserting one bridge at a time and permuting colors on one side.

8. [RootInduction](Network/RootInduction.lean) and [Rooted](Network/Rooted.lean) treat the specified deficient vertex. [Six](Network/Six.lean) and [RootSpacing](Network/RootSpacing.lean) prove the extra switches. [RootRank](Network/RootRank.lean) and [RootTie](Network/RootTie.lean) maximize the rank sum subject to the prescribed colors and exchange two types while keeping it constant. [RootShort](Network/RootShort.lean) handles a marked triangle by three switches. Then [RootLayout](Network/RootLayout.lean) verifies the extra hypotheses of restricted selection. The `Selection` files from [Limited](Selection/Limited.lean) through [Resolve](Selection/Resolve.lean) prove the alternative choices and identify the last gap case. [Gaps](Packing/Gaps.lean) and the files `Network/Gap*.lean` certify the remaining placements, the exterior two-color path interchange and all local improvements.
9. [Targeted](Network/Targeted.lean) and [Strong](Network/Strong.lean) apply that result to the components after splitting. [Assigned](Network/Assigned.lean) and [Orient](Network/Orient.lean) give the simultaneous conclusions. The prescribed versions preserve the colors of all the split edges from any admissible input. Only the separated-root hypothesis refers to the graph after deletion. The conclusion uses the original graph.

## Trust and replay

The critical finite calculations use kernel reduction. `Packing/Data.lean`, `Packing/Book.lean`, `Network/GapData.lean` and `Network/Tests.lean` contain generated data or tests. The generators can be rerun with `python reproduce.py --quick --regenerate` from the distribution root. The logic proves coverage and tests the witnesses. SAT output, search logs, catalog completeness and the generator implementations are outside the trust assumptions. No `sorry`, `admit`, new proof axioms or `native_decide` are needed.

For an optional second kernel pass after a clean build, run

```sh
lake env lean --run Replay.lean
```

[Replay.lean](Replay.lean) imports the compiled declarations, starts with a separate environment over Init and Std, rejects added axioms and uncovered dependencies, and invokes Lean's environment replay. It checks for all the safe total declarations and for the twelve public theorems in particular. As in Lean's replay utility, unsafe and partial compiler auxiliaries are skipped. This uses the same Lean kernel implementation. The first build alone checks the main theorem. The [replay log](../log/replay.txt) records 3,293 declarations including 2,170 theorems, 11 skipped unsafe or partial compiler auxiliaries, and zero new axioms. A preliminary check also guards against collisions when private helper names are normalized for replay.

## Boundaries

The main formalization proves existence, optimality, degree conditions, the exact two obstructions and the prescribed-color, root and bridge theorems. It does not verify the conversion program, its complexity, the bridge census, or the literature claims. The [optional Mathlib files](../interop/README.md) are separate. The human-readable proof is in [the manuscript](../output/pdf/packing.pdf).
