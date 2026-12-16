# Discovery and negative searches

Run these commands in the project root after creating `tmp/`. They use
a POSIX shell. For PowerShell use filenames ending in `.exe` for Rust
binaries. A portable way to supply file input is
`python -c 'import subprocess; subprocess.run(["tmp/search_five.exe"], stdin=open("tmp/five_inputs.txt","rb"), check=True)'`.
The search output is separate from the exact proofs and from the
offline verifier. No experiment in this directory assumes the
conjecture.

## Five ports

```sh
mkdir -p tmp
python experiments/five_inputs.py
rustc --edition=2021 -O experiments/search_five.rs -o tmp/search_five
tmp/search_five <tmp/five_inputs.txt >tmp/poles.txt 2>tmp/poles-counts.txt
tmp/search_five --all-growth <tmp/five_inputs.txt >tmp/growth.txt 2>tmp/growth-counts.txt
python code/five_trees.py
python code/lean_pole.py
```

The extraction needs the full tables. It reads the 160,638 uncolorable
rows at orders 10 through 22 and writes their graph6 fields. For each
ordered two-edge path `u,v,w` delete those vertices. Take surviving
neighbors of `u`, then of `w`, then of `v` as the five terminals.
Relabel remaining vertices in increasing order. Reject a surviving
triangle or square and require five distinct terminals.

| Test | Number of labeled paths |
|---|---:|
| Inspected | 20,987,064 |
| Passed the preceding filters | 43,216 |
| No base state with unequal first pair, including empty support | 32,374 |
| All three equal-pair orbits and no others | 1,546 |
| Also some equal-pair extension after every internal deletion | 16 |
| Previous line and both cut tests | 0 |
| Both cut tests and exactly one deletion with no equal-pair state | 32 |
| Both cut tests and exactly two such deletions | 35 |

The last two rows start from the 1,546 candidates. There is no
isomorphism quotient on these counts. A successful deletion in the
exploration may admit just one of the three orbits. The actual
construction requires all three after each nonexceptional internal
deletion, as well as separate port tests. Those properties were checked
independently. The selected input was
`U????A?O@?A?a?p?M??_oAB?K_@D??E_?BC?@O_?`
with ordered path `8,18,6`. The resulting pins are `0,15,16,17,2`.
The exceptional internal edge has index 18 and endpoints 6 and 18.

The `--all-growth` pass also tries inserting a vertex on each of two
distinct internal edges or port stubs, joining the two inserted
vertices and retesting. It found no piece meeting all search filters
with no exceptional edge. For the smaller version confined to the
candidates printed in the first pass one can instead use
`python experiments/five_grow.py tmp/poles.txt | tmp/search_five --grow`.
The negative search is limited to those inputs and those operations.

## Partners and edge insertions

```sh
mkdir -p tmp
rustc --edition=2021 -O experiments/double.rs -o tmp/double
python experiments/double.py 22
python experiments/five_inputs.py
rustc --edition=2021 -O experiments/expand.rs -o tmp/expand
tmp/expand <tmp/five_inputs.txt
python experiments/snark_inputs.py
for n in 24 26 28 30
do
  tmp/expand <tmp/snark$n.g6
done
python code/reconnect.py
python code/partner.py
```

The first two searches require the full tables. The first examines
disjoint black pairs in the class-I rows, recording joint deletions
and witnesses of partnership. The second searches the class-II rows.
For each graph it enumerates complementary factors with exactly two
odd circuits. For insertion sites on those respective circuits it
records every matching edge joining them, then tests potentially
adjacent partners for nonremovability in the expanded graph.

The third search starts from weak snark lists downloaded from
[House of Graphs](https://houseofgraphs.org/meta-directory/snarks).
`data/snark_inputs.txt` gives the normalized SHA-256 values. Each
call of `expand` stops at the first hit, so its counters at a hit
are intermediate values. The reported insertion counts at that
point include all possible insertions in the last graph. Graphs
before that graph were examined in full. The order-28 input on
row 12,415 gives the 30-vertex example in the paper. The order-30
input on row 14,645 gives the 32-vertex example. New edges stay
at the end of the Rust list. The separate Python check reorders
the expanded edges into graph6 order, explaining the different
indices of the two inserted half-edges. It uses the embedded records,
so it requires no download and works with the compact archive too.

## Construction with six ports

The selected 30-vertex parent of the six-port piece is the sole
record in `Generated_graphs.30.06.sn.cyc4.g6` at the same catalogue.
The source string and normalized digest are in `code/six_pole.py`.
Remove vertices 0 and 10, order the three former neighbors of each
in increasing order and use the first on each side for the main
connection. Run the following commands to regenerate the certificates.

```sh
mkdir -p tmp
python code/six_pole.py
python code/six_trees.py
python code/lean_six.py
rustc --edition=2021 -O code/six_check.rs -o tmp/six_check
python code/replay_six.py
python code/high_girth.py
```

The last command checks the separate large-girth construction at
cyclic connectivity five. The five-port tables use the ten edges of
the complete graph in lexicographic pair order followed by the five
external ports. A row records the level, deletion type, possible
edge set to zero, prescribed local patterns, optional target pattern
and a witness on those fifteen positions. The other finite pieces
store internal edge values first and ordered port values last.

## Cyclic layers

```sh
python experiments/layer_search.py
python code/return_layers.py
```

The first script tries an odd dihedral factor together with a
permutation and a cyclic quotient. It finds the degree-19 permutation
example for the return argument. The second script checks the group,
the subgroups, girth, the predicted first return and all flow equations.
It stores the witness. The general theorem does not depend on the search.

## Testing stronger balance methods

These are numerical diagnostics only. Use NumPy 2.2.6, SciPy 1.15.3,
and optionally set `OPENBLAS_NUM_THREADS=1`. Use a clean `tmp/` for
a cold start since the second program caches matrices and iterates.

```sh
rustc --edition=2021 -O experiments/ring_states.rs -o tmp/ring_states
tmp/ring_states 13
tmp/ring_states 14
python experiments/ring_cone.py 13 1200
python experiments/ring_cone.py 14 2000
python experiments/theta.py 7 7 7
python experiments/theta_fit.py 7 7 7 15000
```

For an all-black circuit, take the coloring on its exterior, leaving
one port at every circuit vertex. The boundary labels sum to zero.
The circuit-edge values are their cyclic prefix XORs up to addition
of a constant. No prefix value can have multiplicity one, since
translating that value to zero would give a removable edge.
A missing value gives a nowhere-zero extension. For a fixed pair
of colors the exterior paths pair up ports with either of those
colors, and independently switching paths gives a whole set of
boundary words with equal contributions. The ring programs group
words and these sets under symmetries and ask whether a nonnegative
combination is consistent with positive extendible mass. At 13 the
numerical loss approached zero. At 14 the run retained mass on all
132 extendible word orbits with residual about 7e-7. Neither a
floating-point residual nor a candidate table is a graph construction.

The theta programs impose conditional sign balance on all three paths
between two cubic branch vertices. At a branch vertex the reference
neighbor is on the cyclically next path. An odd permutation of the
paths therefore reverses the endpoint sign. The (7,7,7) run used
4,920 distinct rows and 3,735 weight variables. The first solver did
not resolve feasibility. The least-squares run found no separator.
This is separate from the exact single-circuit obstruction in
`certificates/obstruction14.txt`, which has its own verifier.
