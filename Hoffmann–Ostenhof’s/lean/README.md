# Formalization boundary

Use the pinned Lean 4.19.0 toolchain and run `lake build` here. The project
depends on the bundled standard library. All declarations below are in
the namespace `Removable`. No separate input theorem about the computed
weights is assumed. The table source is ordinary Lean data.

## Main theorem

[Network.lean](Network.lean) defines `Cubic V E`. Each named edge has two
different endpoints. Each vertex lists its three distinct incident edges,
and an equivalence relates the two presentations. The graph can have
parallel edges. A finite graph is supplied by a list covering the edge
type. A `Tait` assignment uses the three constructors of `Hue`, with all
three different at each vertex. `White e` means that a pair of bits is
assigned to each edge, with zero XOR at each vertex and zero exactly on
edge e.

[Splice.lean](Splice.lean) proves `Cubic.klein_iff_tait` and
`Cubic.white_iff_suppressed` without native evaluation. A quotient on
edge names identifies the two remaining names at each endpoint of the
deleted edge. Each surviving star must receive three distinct colors
of classes. Unconstrained classes account for unused names and entire
circuits lost under suppression. A loop created by splicing repeats a
class at a star, which prevents a coloring. The printed dependencies are
`propext` for the first theorem and `propext`, `Classical.choice` and
`Quot.sound` for the second.

`Access f d u v` is an edge subset avoiding color d whose odd boundary
consists of u and v, with the two equal-end contributions canceling.
For distinct ends in a finite graph this is equivalent to their being
connected after omitting color d. A path gives such a subset, and the
handshake lemma on each component proves the converse. The Lean proofs
use the odd-boundary definition directly. They prove the toggling
construction `Cubic.white_of_access` and the involution and sign change.

[Matching.lean](Matching.lean) defines a perfect matching by requiring
exactly one selected incident edge at each vertex. The equivalence
`Cubic.single_iff_equal` identifies pairs of perfect matchings whose
intersection is precisely the named edge e with proper colorings away
from both ends that give all four flanks one common color.
`Cubic.white_iff_single_or_exposed` proves the equivalence of a
unique-zero flow with the disjunction of the matching criterion and
a Tait coloring with `Access` for that edge. Both proofs use `propext`,
`Classical.choice` and `Quot.sound`, without native evaluation.

### Small cuts

[CutBalance.lean](CutBalance.lean) represents a shore by a Boolean
function on the vertices, with lists enumerating vertices and edges
without repetition. Its crossing function uses both endpoints of each
edge. The theorem `cut_identity` counts incidences in either order.
`sum_two` and `sum_three` give the corresponding port identities.
In [Cut.lean](Cut.lean), `glue_two` and `glue_three` prove that a
prescribed zero set is feasible on the whole graph if and only if
each side admits that zero pattern on its internal and incident
edges. The proofs relabel the nonzero Klein values explicitly.
`black_two`, `white_three` and `white_inside` yield the single-edge
rules, with shore conditions in place of constructed cap graphs.
The reported axioms are `propext`, `Classical.choice` and
`Quot.sound`, with no native evaluation.

### Signed words

[Totals.lean](Totals.lean) supplies the finite sum and involution
arguments. [Balance.lean](Balance.lean) proves completeness of the word
enumeration, cancellation, and the positive-weight criterion. A ring
presents a cyclic edge sequence. The previous and next edges are distinct
from the current edge and occur at opposite ends of it. The two may
coincide in a digon. The edge-count conclusion also assumes injectivity
on the first n entries.

* [ShortCycles.lean](ShortCycles.lean) proves `Cubic.short_hit` for any
  nonempty collection of Tait colorings closed under the defined swaps.
  It finds an access witness away from an arbitrary specified position,
  or away from two specified positions at odd length. With the actual
  graph interpretation this applies within a Kempe class. The theorem
  `Cubic.short_cycle` concludes the existence of two distinct white edges
  and, at odd lengths, a third. Its range is 2 through 13.
* [Results.lean](Results.lean) combines these statements to prove
  `Cubic.short_cycle_flow` directly from a nowhere-zero Klein flow,
  and `Cubic.short_cycle_coloring` from a Tait coloring to proper
  colorability of the suppressed stars.
* [Positions.lean](Positions.lean) additionally proves `Cubic.position_hit`,
  `Cubic.beyond_pair`, and `Cubic.beyond_three`. The latter two use an
  indexing with the first exception at zero. Reindexing an ordinary
  circuit gives the paper's positional statements.
* [Weights.lean](Weights.lean) decodes and rotates the main weights.
  [Table.lean](Table.lean) and [PositionsTable.lean](PositionsTable.lean)
  are produced by `python code/lean_table.py` in the parent directory.
  Any error changing the decoded scores still has to pass Lean's checks
  on all proper words. The executable checks use `native_decide`.
  Their printed axioms include `Lean.ofReduceBool` in addition to
  `propext`, `Classical.choice` and `Quot.sound`. Native compilation and
  execution are therefore part of the trusted computation. The Python
  verifier independently checks the text weights with arbitrary-precision
  integers and a different word enumeration.

## Path divisibility

[PathCount.lean](PathCount.lean) proves `Cubic.path_count`. A
`Chain` presents twelve edges with the prescribed opposite flanks
at the ten internal indices. Its list of representatives is required
to expand under the six explicit color permutations to a list without
duplicates, consisting of Tait colorings closed under the internal
swaps and having no access at the corresponding edges. The length
of the original list is divisible by 1,024. The proof includes the
effect of the six renamings, the zero sum, and evaluation modulo 8,192
on all 6,144 proper words by `native_decide`. The printed dependencies
are `propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`.
Generate [PathTable.lean](PathTable.lean) by running
`python code/lean_path.py` at the project root. Existence of a list of
representatives of a Kempe class in an ordinary finite graph is the
set-theoretic application in the paper.

## Five-port certificate

[Five.lean](Five.lean) gives four results on the fixed 19-vertex
piece with 26 internal edges and 5 ports. The two bits of each value
are a `BitVec 2`. Its theorem `Five.negative` states that a labeling
conserved on the nineteen stars and nonzero except possibly at edge
18 satisfies equality on ports 26 and 27 exactly when edge 18 is
nonzero. The tactic `bv_check` checks the supplied binary LRAT proof.
To generate the proof afresh in a separate copy, replace the line
starting with `bv_check` by `bv_decide?`. From the project root run
`lean lean/Five.lean` with Lean 4.19.0 and its bundled CaDiCaL.
The file name in the resulting suggestion includes the line number.
Use the suggested `bv_check` in the same directory as its generated
certificate. The original certificate was generated in this way.

`Five.positive` checks existence for all required labeled states.
It finds a packed assignment among 495 entries and checks every star
and the exact zero set. `Five.cuts` counts the internal and total cut
sizes on all nineteen-bit subset masks. These two use `native_decide`.
All three use `Lean.ofReduceBool`. The theorem `Five.stars`, with only
`propext` in its axiom list, checks that the incidence triples have
distinct entries and agree exactly with the endpoint and port lists.
The Python generator and the cut and flow replays check the same data.
Run `python code/five_trees.py` then `python code/lean_pole.py` from
the supplement root to regenerate the source.

## Six-port certificate

[Six.lean](Six.lean) uses 39 internal edges followed by six ports
at the vertices in `pins`. Each edge value is a two-bit vector.
`Six.proper` proves equality and nonvanishing of the two triple sums
for every full conserved labeling. `Six.cuts` proves that every subset
of size at least four cuts at least six edges counting incident ports.
The subset is a 28-bit mask, the two sides are counted in six bits
and the largest possible sum is 45. Both theorems use `bv_check`
with the supplied LRAT proofs. Their printed dependencies include
`propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`.

`Six.positive` checks every full request and every one-port request
used in the paper. `Six.internal` handles the 39 single internal
deletions with each prescribed nonzero transmission value. Each proof
finds an actual witness among 372 packed assignments and checks the
specified zero set and all stars. They use `native_decide` with
`propext`, `Lean.ofReduceBool` and `Quot.sound`. `Six.stars` uses
kernel reduction with `propext` and `Quot.sound` to check the
incidence triples against the edge and terminal lists and to check
independence of terminals. The balanced sum expression for the cut
is written explicitly by the generator. Its agreement with the edge
list in `stars` is a separate inspection. The girth and connectivity
tests and the general assembly proof are outside Lean.

Run `python code/six_pole.py` and `python code/lean_six.py` from the
parent directory to regenerate the data and source. To derive new LRAT
proofs in a separate copy, use `python code/lean_six.py --discover`,
run `lean lean/Six.lean` and rerun the generator without the option.
Use Lean 4.19.0 with its bundled CaDiCaL.

## Additional kernel checks

The following printed axiom lists use at most `propext` and `Quot.sound`.

* [EdgeExample.lean](EdgeExample.lean) proves `Example.edgewise`. Its
  concrete 12-vertex graph has the displayed Tait coloring and a Klein
  flow vanishing only on edge 2. For every perfect matching containing 2
  a Boolean partition separates the two ends of 2 and all crossing edges
  belong to that matching. Hence the matching complement cannot contain
  a circuit through both ends. The formal statement supplies the cut.
* [Arithmetic.lean](Arithmetic.lean) proves `Interval.first` and
  `Interval.second` for the integer interpolation inequalities used
  in the sign theorem. The theorem `Interval.shores` checks all 597
  cleared integer inequalities in the six intervals used in the
  marked-vertex reductions. Its printed axiom list is empty. The Moore
  bound, directed-graph and small-shore arguments are in the manuscript.
* [Exchange.lean](Exchange.lean) proves `Exchange.circuit` for an
  arbitrary cyclic list of pairs of binary incidence labels with
  different labels across every vertex. The number of edges with
  differing end labels has the same parity as the length. Identifying
  those edges after a matching exchange is done in the paper.

Lean does not certify the entire conjecture, the translation to integer
flows, length-14 arguments, path rank, iterated cut reductions, the k = 20
walk inequalities, tree realizations, family theorems, census software
or catalogues.
