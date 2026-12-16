# An edge in at most seventeen monochromatic fours at order 45

[Proof note](../output/pdf/seventeen.pdf) · [LaTeX](../seventeen.tex) · [24 graphs](low21.g6) · [Local replay](final18.log) · [Degree replay](seventeen.log) · [Second degree check](again18.log) · [Negative tests](challenge18.log)

Any red–blue colouring of the edges of K₄₅ with no monochromatic K₅ has an edge in at most 17 monochromatic K₄s. A counterexample to R(5,5) ≤ 45 would have to survive this test. The exclusion here concerns the case with at least 18 fours at every edge.

The argument uses R(4,5) = 25 and the respective edge maxima 114 and 122 in (4,5) graphs on 22 and 23 vertices, as in [Angeltveit and McKay, p. 13](https://arxiv.org/pdf/2409.15709). The local classification and all other finite checks are rebuilt here. The regular-degree case uses only row I in the small [incidence proof](../output/pdf/incidence.pdf). The other two rows and the large conference archives are unnecessary. The [companion local note](../output/pdf/ceiling.pdf) explains the root choice and row comparisons at the earlier threshold.

## Replay

A 64-bit build is required for the large streams. Use a system with room for the 3.5 GB of local proof data, several GB of free memory and a Rust compiler. The verifier reads one private-graph record per worker and reuses its buffer. This avoids loading the largest stream of 2,126,557,321 bytes into one allocation. The principal check needs only the Rust standard library and the files supplied. The optional tests use Python and Lean without extra packages. The research runs used Rust 1.97, Python 3.12 and Lean 4.8.

Check the archive digest against the sidecar file, extract, and check every member with `sha256sum -c SHA256SUMS` at the extracted root, or an equivalent SHA-256 tool. From `glue45/high`, in PowerShell 7 run

```powershell
.\replay18.ps1 -Workers 8
```

For the extra checks use `-Challenge -Python "path/to/python.exe" -Lean "path/to/lean.exe"`. Equivalent commands on a POSIX system follow.

```sh
set -e
rustc --edition=2021 -O -C overflow-checks=yes verify18.rs -o local18
THREADS=8 ./local18
rustc --edition=2021 -O -C overflow-checks=yes seventeen.rs -o degree18
./degree18
(cd ../regular/incidence && rustc --edition=2021 -O -C overflow-checks=yes verify.rs -o rows && ./rows)
```

All three programs must exit successfully. Compare against the included transcripts. The first must give 58 labelled completions, 24 types, 1,182,065 initial cases, 3,496,671,292 nodes and 2,048,500,763 leaves. The second must certify 8,118 oriented choices, 317 empty and 1,405 strict interval cases. The third checks the small edge and four-set inequalities used in the parity obstruction. Row I by itself suffices.

For the optional independent calculations, mutations and Lean proofs, continue in the same directory.

```sh
python3 -B match18.py
rustc --edition=2021 -O -C overflow-checks=yes subsets.rs -o subsets18
./subsets18
python3 -B again18.py
python3 -B challenge18.py ./local18 ./degree18
lean Triangle.lean
lean Prices.lean
(cd ../regular/incidence && python3 -B recheck.py && python3 -B challenge.py ./rows)
```

[Triangle.lean](Triangle.lean) proves the inequality selecting a vertex in the regular local case. [Prices.lean](Prices.lean) proves the parity lower bound per column and the signed-integer deduction from the scaled, expanded norm inequality to the lower bound in (5). The matrix expansion, the catalogue enumeration and the search checkers are outside Lean.

## Certificates

### Local classification

[verify18.rs](verify18.rs) uses [catalog.rs](catalog.rs), [graph.rs](../regular/multiple/graph.rs) and [links.rs](links.rs). The rows in [parts18.txt](parts18.txt) have a letter C or D, an order and one decimal mask per vertex. Bit j of mask i means adjacency of i and j. Each order is checked by generating it independently and matching the supplied list by explicit permutations. No supplied counts are treated as a completeness guarantee.

For each `b18_pN_K.proof`, N is the local order, K the maximum degree. In file order of D, each record consists of a little-endian unsigned eight-byte length and that many proof bytes. There is one tree for each qualifying C in file order. The two degree intervals and the regular root inequality determine eligibility. Every preorder byte specifies one action.

| Byte | Meaning |
| --- | --- |
| 0–239 | Low nibble names the next row, high nibble gives the number of legal children capped at fourteen. The checker reconstructs every child in increasing mask order. |
| 253 | Completed assignment passes. Test all vertices and both clique conditions, then keep the graph. |
| 254 | A private vertex cannot achieve a permitted degree. |
| 255 | A completed assignment fails the triangle requirement on the private side. |

All other bytes are invalid. A row with zero children closes a branch. Counts never determine which children are visited. Trailing and missing nodes are errors. The verifier matches the graph classes at accepting leaves in both directions with [discovery18.txt](discovery18.txt). [match18.py](match18.py) compares another saved labelling from the initial independent run, checks subsets directly, and verifies the order-preserving graph6 export. Only the supplied list and its exact match to the reconstructed classes matter for the handoff.

### Crossing and degree inequalities

[seventeen.rs](seventeen.rs) needs [discovery18.txt](discovery18.txt), [rate5.cert](rate5.cert) and [choices.cert](choices.cert). The first certificate gives one G record of 21 row masks per graph, a W record giving a count, then that many positive weights with the 21 integer coordinates and a constant coordinate. Graph order and labelling are checked before using the coefficients. The crossing proof uses 381 vectors. The checker also reconstructs the three overlap counts by extending injections, preserving every edge and nonedge after the colour swap.

In the second certificate, each W line gives 14 integers in the order of the table on page 7. A P line gives r, p, the lower and upper values of z, and a zero-based W index. Index −1 requires a nonempty group whose choices are empty. All other indices require a strictly positive contradiction margin. The checker enforces signs on multipliers and exactly-once coverage. The integer coefficients were found with numerical optimization. No optimization result is trusted.

[subsets.rs](subsets.rs) instead enumerates all target subsets and writes `subset-check.txt`. [again18.py](again18.py) uses those results, exact rational arithmetic, and a separate enumeration by T and O for each individual triple. It can report more vacancies because it does not combine values of z into intervals.

## Optional local regeneration

In a fresh copy use a C++20 compiler with BMI2 intrinsics and assertions active.

```sh
c++ -O3 -std=c++20 -march=native -pthread ../census.cpp -o census
(cd .. && ./high/census)
c++ -O3 -std=c++20 -march=native -pthread privates.cpp -o privates
./privates
c++ -O3 -std=c++20 -march=native -pthread classify.cpp -o classify
./classify 6
```

The C++ generator constructs a dictionary from permutations of full neighbourhoods. The Rust verifier instead constructs possible contacts on each induced subgraph from scratch. The two nonempty `.open` files are discovery data only. The independent verifier reconstructs all completions from the proof streams. The regeneration commands leave the two integer certificates unchanged.
