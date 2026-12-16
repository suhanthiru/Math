# Removable edges in cubic graphs

This research supplement accompanies [the manuscript](output/pdf/removable.pdf).
The starting point is [Hoffmann-Ostenhof’s question](https://www.openproblemgarden.org/op/3_edge_coloring_conjecture).
The general question is unresolved here. No all-black graph was found.

## Results and scope

* Every circuit of length 2 through 13 in a Tait-colorable cubic graph has
  at least two removable edges at even lengths and at least three at odd
  lengths. The bounds hold separately for exposure as a bicolored chord
  within each Kempe class, with possibly different colorings. The text
  proves additional positional restrictions. A length-14 certificate
  shows exactly where one proof method stops. Ten consecutive internal
  edges without exposure imply a class size divisible by 1,024, counted
  up to color names. These conclusions include formal Lean proofs of
  the short-circuit and path arguments.
* On an entirely unexposed 14-circuit every Kempe class in which
  exposure is absent has size at least 184,320 and divisible by 61,440
  up to color names. On an all-black 14-circuit the nonempty subsets
  whose simultaneous deletion preserves a nowhere-zero 4-flow are
  precisely the matchings of size at least two. All 77 disjoint pairs
  occur among at least 154 four-edge masks that each join the same
  two distinct circuits of some even 2-factor. The factor may depend
  on the mask. A reconnection lemma
  identifies these partners among other black edges by a chord test
  in a smaller graph. Every all-black circuit of length 15 through
  25 also has two edges joining the same pair of circuits in some
  even 2-factor, so those two edges are jointly removable.
* A counterexample must have girth at least 14. It would imply a simple
  cyclically four-edge-connected graph of at least this girth with all
  white edges contained in a pair of adjacent edges. The converse also
  holds. A cut alone does not assert that a specified all-black graph
  has high cyclic connectivity. Existence of a counterexample is also
  equivalent to existence with exactly two disjoint white edges
  joined by a black edge, or with exactly two disjoint white edges
  whose subdivision and connection destroys colorability.
* A counterexample would also imply a simple connected nonbipartite
  Tait-colorable cubic graph with no cyclic cut of size below five,
  at least 248 vertices, and at most eight white edges covered by
  three vertices. Another reduction gives at least 210 vertices and
  a cover by nine vertices, with every cyclic five-cut isolating a
  pentagon. These two implications go in one direction.
* The conjecture holds for cubic Cayley graphs on inverse-closed generating
  sets consisting of elements of even order. For an even-order inverse
  pair, both cycle conclusions hold if that order has at most one
  distinct odd prime divisor, or under the more general subgroup tests
  in the paper. A nonbipartite example of girth 18 and order 188,760
  distinguishes the two-walk proof from the separate exchanges.
  For an odd-order inverse
  pair the paper gives a transversal construction and two cyclic-layer
  criteria. The second layer criterion covers examples of arbitrarily
  large girth that escape the preceding two tests. Both Black and White
  Cycle conclusions hold for the three-involution generating sets,
  for all three odd-order criteria, for the bipartite case and for
  Hamiltonian cubic graphs.
* There is a removable edge if some even 2-factor has a choice of
  alternating vertex signs with at most 20 same-sign matching edges.
  The argument through 18 needs only two small intervals after the
  girth reduction. The additional case 20 uses exact walk counts.
  At girth at least 2r + 2 with r ≥ 6, a counterexample would require
  more than 3·2^r/(2r) same-sign edges for every such choice. The sign
  condition is stronger than just having a large cut.
* If a connected counterexample admits a 2-factor of two circuits,
  every such factor would have two even chordless circuits. There
  would be at least 32 such factors, and the eigenvalue 1 of the
  adjacency matrix would have multiplicity at least six. Equality
  at 32 factors requires a five-dimensional affine space of matching
  indicators with just three possible types of tree on their vertex
  labels. Spectral equality further restricts this to two types. More generally, in each Kempe class the number of even
  2-factors attaining the minimum circuit count c would be at least
  2^(c+2). This follows by counting Tait colorings with prescribed
  colors on two sets of edges modulo two. The supplied example on 1,216 vertices of girth 14 has multiplicity one and
  explicit witnesses for all of its 1,824 edges.
* Every finite subcubic forest without isolated vertices can be the
  entire induced graph of black edges at cyclic edge connectivity six,
  or at cyclic edge connectivity five and arbitrarily large girth.
  The host is connected, simple, nonbipartite, cubic and Tait-colorable.
  If a black circuit exists, there is one with only one additional
  pendant black edge per circuit vertex and no other black edges,
  at cyclic connectivity six, or at five with every other circuit
  arbitrarily long.
* Smaller examples give two induced copies of any nontrivial finite subcubic tree as the
  entire nontrivial black subgraph, even with no cyclic cut of size below
  four. This permits arbitrarily deep balls at a vertex with no white
  edges in the ball. In the proof a black edge is a nonremovable edge.
  A second construction realizes two induced copies of any tree with
  at least three leaves and all nonleaves of degree three at cyclic
  edge connectivity five. The only other nontrivial black components
  are isolated edges, one per leaf.
* The connected simple catalogues through order 22 contain 7,710,236
  nonbipartite class-I graphs. Every one has a white circuit and no black
  circuit. At each even order 8 through 22 the unique minimum is n/2 + 6
  white edges. These last assertions are finite, subject to the catalogue
  scope, and are not proposed as proofs for arbitrary orders.
* In all, the computations include 8,174,451 catalogue rows and
  273,269,175 single-edge deletion tests of colorable inputs. The
  manuscript gives the precise list of additional girth-restricted orders.
  A separate finite example has a removable edge which is never a chord
  of any 2-factor.

Read [the search record](LITERATURE.md) for the literature check, including
the incomplete access to Luo, Hao and Zhang. No claim of first publication
is made. The graph in the 12-vertex certificate refutes only an edgewise
converse. The length-14 array consists of words and weights, not a graph.

## Reproduce the results

Run the following commands from this directory. The main checks use the
standard library of Python 3.12. Other tested versions were Rust 1.97.0,
Lean 4.19.0 with its bundled Std and Lake, and pdfTeX 1.40.28 (MiKTeX
25.12). No Mathlib or external Rust crates are needed. Use the Python
executable on your PATH, replacing `python` with `python3` on systems
that require it.

```text
python code/verify.py
python code/verify.py --extended
python code/verify.py --lean
python code/verify.py --all --jobs 2
```

The first command checks the integer weights, the obstruction, the path
rank and congruence, the length-14 bounds, the two intervals, the walk
inequalities, the compact and Lean table generators, the reconnections,
the 12-vertex graph, the 30- and 32-vertex partner examples, the finite pieces
of the large-girth construction, ladder examples and summary totals. The extended
check includes the two- through four-port experiments, the directed
and matching exchanges through order 16, the two frame examples, the
tree and forest constructions and the Cayley tests. The full check also builds Lean,
compiles the six Rust programs, rechecks cyclic cuts on the seven
saved forest graphs, tests the directed lemma through seven
vertices, regenerates all tabulated masks and witnesses by XOR search
with the smoothing cross-check, and runs the independent matching
enumerator and two-circuit parity test through order 22. It also regenerates the six aggregate CSV
files from the saved rows. The complete check is computationally
expensive. Its temporary copy of the input tables takes about 101 MB.
The full census needs the full archive or regenerated tables. The smaller
archive supplies the tables through order 16 for the default and
extended checks. No network is needed for either if the indicated
toolchains are installed.

The verification driver works in a temporary subdirectory of `tmp/`
and compares regenerated certificates with the distributed ones.
`lake build` also writes the normal build cache inside `lean/`. Running
individual generators directly will rewrite their corresponding products.
For a read-only check of the three weight files and the obstruction
alone, even without the graph data, use

```text
python code/check_weights.py
python code/check_barrier.py
python code/intervals.py
python code/sign_walks.py
```

### Try one graph

These examples work in both PowerShell and a POSIX shell.

```text
python code/flows.py 'KsX@?gQA?H_Y'
python code/flows.py '[2,[[0,1],[0,1],[0,1]]]'
python code/flows.py '[4,[[0,1],[0,1],[2,3],[2,3],[0,2],[1,3]]]'
```

The output lists the edges and a flow dictionary. The key `base` gives
the initial assignment. A decimal index gives the assignment with that
edge deleted, represented by a single zero, or `null` if the exact
search failed. Nonzero labels are 1, 2 and 3, added by bitwise XOR.
Call an edge white only if the base assignment also exists. All indices
are zero-based. In the JSON input each occurrence is a different edge,
including parallel occurrences. Loops count twice in the degree.
In short-header graph6 input, enumerate the upper triangle by increasing
larger endpoint, then increasing smaller endpoint. The reference code is
intended for small instances. It splices series paths, keeps parallel
edges and discards entire 2-regular components when checking a deletion.

### Build the formal proofs

```powershell
Push-Location lean
lake build
Pop-Location
```

On a POSIX system run `(cd lean && lake build)`. The version is pinned in
`lean/lean-toolchain`. See [the Lean notes](lean/README.md) for exact
definitions, trusted computation, and exclusions. The Lake log includes
the axiom lists. `python code/lean_table.py` regenerates the two Lean data
files for short circuits. Run `python code/lean_path.py` for the path
table and `python code/paper_table.py` for the compact appendix.

### Compile the paper

The files are self-contained apart from standard LaTeX packages listed
in `paper/removable.tex`. Compile twice, from `paper/`. Neither BibTeX
nor shell escape nor an external graphics converter is needed.

```powershell
New-Item -ItemType Directory -Force output/pdf | Out-Null
Push-Location paper
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=../output/pdf removable.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=../output/pdf removable.tex
Pop-Location
```

### Replay the tables separately

```powershell
New-Item -ItemType Directory -Force tmp | Out-Null
rustc --edition=2021 -O code/census.rs -o tmp/census.exe
rustc --edition=2021 -O code/pair_audit.rs -o tmp/pair_audit.exe
python code/pair_audit.py
rustc --edition=2021 -O code/matchings.rs -o tmp/matchings.exe
rustc --edition=2021 -O code/permutation.rs -o tmp/permutation.exe
rustc --edition=2021 -O code/digraph_test.rs -o tmp/digraph_test.exe
rustc --edition=2021 -O code/six_check.rs -o tmp/six_check.exe
python code/replay_six.py
python code/replay.py --flows --max-n 16
python code/replay.py --matchings
python code/permutation.py
python code/white_stars.py
python code/replay.py --flows --jobs 2
./tmp/digraph_test.exe 7
```

On POSIX use `mkdir -p tmp` and omit `.exe` in the compile and launch
commands. The replay program selects the executable for the platform.
The optional `--min-n` and `--max-n` flags restrict order inclusively.
`--matchings` only processes orders through 22. The complete matching
replay writes `data/matchings.csv` and the flow replay checks each row
against the decompressed original bytes.

To recompute only the summaries and extremal lists from supplied tables
without running the two solvers, use

```text
python code/run_census.py --from-tables
python code/run_extra.py --from-tables --jobs 2
```

To download missing upstream graph6 inputs and regenerate every table,
compile `census` first, then run these commands in a clean working copy.

```text
python code/run_census.py --download
python code/run_extra.py --download --jobs 2
```

Each input URL consists of `https://houseofgraphs.org/data/cubics/` and
the first field of `data/inputs.txt` or `data/extra_inputs.txt`.
Each record gives the filename, number of graphs, and SHA-256 of the
decompressed graph6 bytes with CRLF normalized to LF. The default replay
constructs these bytes from the first column of the saved output.
The catalogue source is [House of Graphs](https://houseofgraphs.org/Cubic).
Exhaustion refers to the downloaded rows. There is no independent proof of
completeness or nonisomorphism of the catalogues.

### Table fields

`data/tables/<input>.tsv.gz` contains one line per input and no header.
The fields are tab-separated.

| Position | Interpretation |
|---|---|
| 1 | Original graph6 record |
| 2 | Bipartite flag |
| 3 | Girth |
| 4 | Initial Klein assignment as a digit string |
| 5 | Removable mask as a hexadecimal integer, edge 0 at the low bit |
| 6 | Whether the white subgraph contains a circuit |
| 7 | Whether the black subgraph contains a circuit |
| 8 onward | Through order 16, one digit string per white edge in increasing edge order |

For a graph without an initial flow, fields 4–7 are dashes. In Python,
`int(mask,16) >> j & 1` is the status of edge `j`. Tables above order 16
save the initial assignment and mask. The deterministic backtracker
regenerates deletion flows on demand. The Rust program accepts
`--witness` to emit them and `--check` to require agreement with physical
suppression and direct coloring. It takes short-header graph6 records
of simple cubic graphs on standard input, up to 62 vertices.
The independent count in `data/permutation.csv` compares Hamiltonian
cycles after removing two adjacent vertices to two-circuit factors in
the original graph. The Rust program uses path enumeration for the former
and matching enumeration for the latter. With `python code/permutation.py
--max-n 16` one can also test just the small archive. The fields
`even_incidence` and `even_pairs` count graphs with a permutation factor
passing all single-edge and pair parity tests on those factors. The pair
test includes repeated edges. A row for an edge is nonzero if some surviving
edge lies on an odd number of the corresponding Hamiltonian circuits.
The same CSV has unordered perfect matching pair counts. `single_pairs`
and `single_edges` count, on colorable inputs, pairs sharing one edge
and the distinct edges so witnessed. `odd_gap_edges` restricts the
witnesses to pairs with at least one matching in a disjoint pair.
This detects the odd-distance chords of bicolored circuits. The `tf_`
fields restrict to colorable triangle-free rows. Each such input
through order 22 has a witness of this more restrictive kind.
The pair criterion together with bicolored chords, allowing either
parity of the chord distance, decides deletions by a theorem in
[Matching.lean](lean/Matching.lean).

The independent Rust matching program reads the tabular results and
compares every initially feasible deletion with the parity criterion.
Negative decisions here were made by exhaustive search. No conjecture
counterexample was found, so there is no candidate UNSAT certificate.

The two sets of `summary.csv`, `histogram.csv` and `few_white.csv` files,
with and without the `extra_` prefix, give the aggregates, full
distributions and up to twelve minimum rows per nonbipartite class.
The source row in those lists is one-based. The corresponding small graph
isomorphisms and the predicted black edge indices are in `ladders.json`.

### Rebuild the additional checks individually

```text
python code/path_rank.py
python code/path_mod.py
python code/fourteen.py
python code/parallel.py
python code/pair_words.py
python code/reconnect.py
python code/partner.py
python code/factors.py
python code/check_cuts.py
python code/four_ports.py
python code/four_glue.py
python code/transversals.py
python code/planes.py
python code/eight.py
python code/ladders.py
python code/black_trees.py
python code/five_trees.py
python code/lean_pole.py
python code/six_pole.py
python code/six_trees.py
python code/lean_six.py
python code/high_girth.py
python code/small_shores.py
python code/shore_catalogue.py
python code/check_structures.py --max-n 16
python code/frames.py --replay
python code/perm_lift.py
python code/audit_walks.py
python code/cayley_example.py
python code/inverse.py --degree 7
python code/paired.py
python code/odd_layers.py
python code/return_layers.py
```

The file `path_mod.txt` specifies triples (index, mask, weight) for
the linear word congruence. The file `fourteen.json` stores the six
integer kernel columns by dihedral orbit, seventeen inequalities, and
separating functions for the two smallest possible class sizes.
The verifier performs modular elimination, checks all word and cube
identities, computes the lattice basis, and enumerates the remaining
small integral cases. The file `reconnect.json` records small-graph
checks and separate examples illustrating the limits of the pair test.
The examples in `partner.json` and `partner32.json` each have two adjacent
black partners of a black edge. Their perfect matchings and all positive
deletions are recorded. No network access is required to rebuild them.
The plane tests in `planes.py` construct families of induced
two-circuit factors to check direction recovery, matrix ranks and
the equality conditions. The independent auxiliary check in
`eight.py` enumerates alternating forms that could occur if exactly
eight minimizing matchings choose one edge. It shows that in this
case their indicator vectors form an affine three-space. This
check is supplementary. The manuscript proves the bound of 32
without any computer enumeration.

The file `four_glue.json` records tests of the two four-port rules.
The full census check also rebuilds `white_stars.json`, listing all
39 graphs attaining the minimum number of vertices with all three
incident edges white at their order, among colorable inputs through
order 22. Both flow and coloring routines retest their statuses.

The graph6 record, labeled flows and 154 collections of six paths for
the fixed piece Y appear in `six_pole.json`. The file `six_trees.json.gz`
gives 85 size and digest records and seven fully specified constructions
including all their positive deletion witnesses. Each row lists a hole
and the changes from the initial assignment. The generator checks the
changes locally. The independent `replay_six.py` reconstructs full flows
and runs `six_check` on every saved graph. The file `high_girth.json`
contains assignments for all the finite extension tests, with the
paths used to check connectivity. The graph of large girth itself is
constructed mathematically, since its iterated covers grow quickly.

The two small-shore programs enumerate the same 1,091 survivors
in two ways. The first adds four marks to forests, uses no external
data and checks each of ten five-port types both by flow search and
by matching. The second removes one vertex and an edge from each
eligible catalogue graph through order 16. It compares the resulting
sets of canonical edge lists with `small_shores.json.gz`.

The two `missing_*_chord.json` files deliberately document the first
exception for each of two predicates. The same graph and edge happen to
be first for both. `boundaries.json` and `four_ports.json` give
representative labeled shore and port witnesses, keyed by base or
deleted edge. `black_trees.json.gz` contains representative trees and a
radius-six ball with the graph, two embeddings, black indices, and all
white deletion assignments. The five-port analogue `five_trees.json.gz`
has the 495 labeled port extensions and a radius-five example. For
compressed certificates use `gzip.open` followed by `json.load`.
The code recomputes and checks the cut cancellation for each negative
answer. `lean_pole.py` translates the five-port witnesses into
`lean/Five.lean`. The binary LRAT certificate in `lean/` is needed
when building that file. `cayley.json` contains witnesses for both
generator classes in the 7,200-vertex three-involution example.
`inverse.json` gives the test counts and explicit examples from the
even-order inverse-pair construction. The two alternating walks and
Klein flows for the larger even-order case are in `paired.json.gz`.
Vertices in this file are numbered by breadth-first discovery from
the identity using x, its inverse, then a. Sort unordered pairs of
vertex indices lexicographically after putting the smaller index first.
`odd_layers.json.gz` and
`return_layers.json.gz` give layer colorings and deletion witnesses
on 105,840 and 176,400 vertices. The file `permutation_lift.json` supplies the matching, shifts and
six base circuits for the 1,216-vertex example. The program
`perm_lift.py` checks the cofactor, all 19 modular determinants,
girth, the permutation factor and all 1,824 deletion flows.
The frame certificates store
colorings covering all edges as chords. Their replay constructs each
actual deletion assignment. Running `python code/frames.py` instead
repeats the seeded witness search.

The file `sign_walks.json.gz` in `certificates/` records the integer
multipliers for the 19 ideal sizes excluded when k = 20. The walk
verifier constructs all equations and inequalities and sums their
weighted rows. The audit script independently recomputes each coefficient
using the prefixes of the oriented walks. It then checks the equations
on eight actual ideals using the two frame examples.

### Optional discovery of the numerical certificates

The proofs require only integer arithmetic. To repeat the floating-point
search, install NumPy 2.2.6 and SciPy 1.15.3 in a separate environment
and run

```text
python code/find_weights.py
python code/barrier.py
python code/path_mod.py --generate
python code/find_fourteen.py
python code/find_parallel.py
python code/find_pair_words.py 15 16 17 18 19 20 21 22 23 24 25
python code/find_walks.py
python code/check_weights.py
python code/check_barrier.py
python code/sign_walks.py
python code/lean_table.py
python code/lean_path.py
python code/paper_table.py
```

An LP solver can give different valid weights or a different feasible
basis across platforms. Preserve the distributed originals before this
step. Only the exact checks enter the proof. The main proof requires none of the optional
search software. See [experimental notes](experiments/README.md) for
the pair and insertion experiments, five-port search, layer search
and exploratory numerical tests.

### Archive integrity

The distribution contains a compact proof archive and a full research
archive. Either extracts into a directory named `removable`. Extract
one into a fresh destination. At the top of that directory, validate
the files with `sha256sum -c SHA256SUMS` or use the Python check below
from the directory containing the ZIP files.

```text
python -m zipfile -e removable-proof.zip audit
cd audit/removable
python code/check_integrity.py
```

Run `python code/package.py --compact` here to rebuild only the small
archive. With the complete data, `python code/package.py` produces both
archives under `output/`, reads every member back, checks the internal
SHA-256 digests and writes `output/SHA256SUMS` for the PDF and both ZIPs.
Repacking preserves the existing PDF bytes. A fresh LaTeX build can
change the digest through PDF metadata.
