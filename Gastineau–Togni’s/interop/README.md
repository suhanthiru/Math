# The statements in Mathlib

The files here use [Mathlib v4.24.0](https://github.com/leanprover-community/mathlib4/tree/v4.24.0) at commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` with Lean 4.24.0. The main project in [formal](../formal/README.md) works without Mathlib.

## Scope

[**MathlibPacking.lean**](MathlibPacking.lean) imports the main formalization and proves the translation to the usual `SimpleGraph`. The color type is `Fin 4`. The edge type is the subtype `G.edgeSet`. The separation condition uses `G.lineGraph.dist` computed in the original graph. The proof includes reachability in the line graph, the correspondence of incident edges, lengths of walks and degree counts, and the isomorphism condition for both exceptions. It uses an outer pentagon and inner pentagram for the named graphs and checks the translations from the two-pentagon labeling by kernel evaluation.

- `CubicPacking.gastineau_togni` expands the exact conjecture, with ordinary colors 0, 1, 2 and special color 3.
- `CubicPacking.minimum_packing` also minimizes the size of the fourth class over all partial three-edge-colorings, with both endpoints of every special edge of degree three in the original graph.
- `CubicPacking.prescribed_packing` preserves any feasible family of missing ordinary colors given by a function from vertices to finite subsets of `Fin 3`.
- `CubicPacking.fixed_edges` keeps all prescribed colors of a minimum partial coloring on a set S when deleting S leaves resistance unchanged. Its `afterDeleting` minimizes the number of blanks over colorings with the ordinary incidence test imposed only outside S. Every label in S is free, so none contributes to the minimum.
- `CubicPacking.bridge_resistance` proves this equality whenever S consists of bridges. `CubicPacking.bridge_packing` protects all bridges and keeps their given colors from any optimum, with no exclusion premise. These use Mathlib's `G.IsBridge` and prove that a bridge determines the one-edge cut required by the core.
- `CubicPacking.root_packing` takes a vertex of degree at most two. Its conclusion `ClearAt` requires distance at least two in `G.dist` between that vertex and each special endpoint.
- `CubicPacking.assigned_packing` allows such a choice per component after deleting a nonempty set S of bridges. It uses reachability in the graph with S removed, and computes all distances in G.
- `CubicPacking.specified_bridge` imposes `ClearAt` at both ends of a specified bridge and at some end of every other bridge, all at once. In these last two results the bridges in the cut stay clear of special edges. Their ordinary colors may change.
- `CubicPacking.root_with_colors` gives both `ClearAt` and the prescribed absent colors in a single optimum.
- `CubicPacking.fixed_with_roots` combines the equality of resistances with fixed colors, ordinary incidences and one protected root per resulting component for arbitrary nonempty S. Distinct roots have to be unreachable from one another after deletion.
- `CubicPacking.specified_with_colors` preserves all bridge colors of a given minimum coloring and attains the endpoint bounds of `specified_bridge`.
- `CubicPacking.characterization` proves both implications of the subcubic classification.
- `CubicPacking.above_twelve` gives the consequence for Question 3.8 at k = 3.

[**Sharpness.lean**](Sharpness.lean) uses Mathlib's simple graph modules and the finite marriage theorem. It is independent of the proof of the main theorem.

- `Sharpness.Wiring.close` applies to any nonempty finite family of the nine-vertex blocks whose ports are paired across distinct blocks. Any assignment for which the first three classes are matchings has two distinct fourth-color edges at line-graph distance at most four. The kernel checks the local search and short routes. A sum over incidences gives the obstruction.
- `Sharpness.Wiring.question_3_8` builds the inflation of a prism of circumference n+3 for every natural number n. It proves the resulting simple graph is connected, has degree three everywhere, has more than n vertices, and admits no (1,1,1,k)-packing edge-coloring for k ≥ 4. Theorems `bridgeless` and `prism_simple` also check that the inflated prisms are bridgeless and their bases are simple.
- `Sharpness.Wiring.exact_counts` treats any connected inflation specified by a pairing of the ports between blocks and having at most one join between any two blocks. It proves the lower bound of one defect per block in every partial coloring, exact cardinality in every packing, the lower bound on the number of pairs at distance four, and simultaneous attainment. The formal count uses ordered pairs of distinct edges, giving t pairs for t blocks and hence t/2 unordered pairs. The construction chooses distinct edges by Hall's theorem and checks all rotations of the local coloring.

[**CycleRank.lean**](CycleRank.lean) proves the numerical bound from the section on the size of a minimum fourth class. It imports the standard graph model from MathlibPacking.

- `CubicPacking.cycle_rank` proves 3r(G) + |V| ≤ |E| + 1 for all finite connected simple subcubic graphs, including the two exceptions.
- `CubicPacking.cubic_resistance` specializes the result to 6r(G) ≤ |V| + 2 for cubic graphs.
- `CubicPacking.bounded_packing` verifies the combined optimality, separation in the original line graph and vertex-count bound outside the two exceptions. The human proof also classifies the cases of equality and one unit of slack. That classification is separate from the Lean statement.

## Replay

Start at the root of the distribution. With git, Python, Lean and Lake available, prepare a separate Mathlib checkout and fetch just the required compiled modules.

```sh
git clone --depth 1 --branch v4.24.0 https://github.com/leanprover-community/mathlib4.git mathlib4
cd mathlib4
git rev-parse HEAD
lake exe cache get Mathlib.Combinatorics.SimpleGraph.LineGraph Mathlib.Combinatorics.SimpleGraph.Metric Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Combinatorics.Hall.Finite Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Sum Mathlib.Data.Fintype.Prod
cd ..
python reproduce.py --quick --mathlib mathlib4
```

If the prebuilt cache is unavailable, substitute `lake build` for `lake exe cache get` with the same module names. The driver runs the main project build, points `LEAN_PATH` at the project, the Mathlib checkout and its built dependencies, then checks the three files and prints the axioms of the public theorems. These files are optional and are not prerequisites for `cd formal` followed by `lake build`.

The captured theorem dependencies are in [mathlib.txt](../log/mathlib.txt), [sharp-lean.txt](../log/sharp-lean.txt) and [cycle-lean.txt](../log/cycle-lean.txt).
