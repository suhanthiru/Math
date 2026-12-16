# An incident edge in at most 18 monochromatic fours

[Four-page note](../output/pdf/ceiling.pdf) · [LaTeX](../ceiling.tex) · [Lean proof](Triangle.lean) · [Rust replay](checked.log) · [Negative controls](challenge.log)

Every vertex of a hypothetical clean order-45 colouring whose red degree differs from 22 has an incident edge in its less frequent colour that lies in at most 18 monochromatic fours. In the 22-regular case, some edge lies in at most 17. This gives a necessary condition for every clean colouring of order 45. It leaves the existence question open.

The main calculation proves a local theorem in its own right. Every graph of order 20 or 21 without a clique of order four or an independent five has a vertex in at most 18 triangles. The proof uses no order-20 or order-21 catalogue or edge-count bound. It reconstructs all small catalogues, including the nine-vertex checks. Only the application to order 45 uses the established value R(4,5) = 25 and the small [incidence argument](../output/pdf/incidence.pdf). The second and third rows in the latter note are unnecessary here.

## Verification

The extracted archive includes both arguments. After checking the hashes from the extracted root with `sha256sum -c SHA256SUMS`, enter `glue45/high`. On Windows in PowerShell 7 with Rust installed, run

```powershell
.\replay.ps1 -Workers 4
```

For all negative tests, an independent Python check of the incidence inequalities and a Lean run, add `-Challenge -Python "full/path/to/python.exe" -Lean "full/path/to/lean.exe"`. Tested with Rust 1.97, Python 3.12 and Lean 4.8 without Mathlib. The proof checkers use only their standard libraries.

Equivalent commands on a POSIX system are

```sh
rustc --edition=2021 -O -C overflow-checks=yes verify.rs -o verify
THREADS=4 ./verify
python3 -B challenge.py ./verify
lean Triangle.lean
cd ../regular/incidence
rustc --edition=2021 -O -C overflow-checks=yes verify.rs -o verify
./verify
python3 -B recheck.py
python3 -B challenge.py ./verify
```

Require a normal exit from each command. For the main proof the final line must give 684,440 initial cases, 77,666,672 nodes and 43,769,179 leaves. The additional steps check the Lean lemma and all five damaged incidence certificates as well as seven damaged local proofs or catalogues. The incidence checker also checks two inequalities for a separate result in the companion note. The large conference archive is unnecessary for the present theorem.

## Format and independent coverage

[parts.txt](parts.txt) specifies one matrix per line. The letter C or D and the order precede the rows, which are decimal masks. Bit j in row i means edge ij. Within each order the file order determines the order of representatives. [catalog.rs](catalog.rs) uses [graph.rs](../regular/multiple/graph.rs) for exact isomorphism testing and constructs both catalogues by augmentation. Every supplied matrix must match one generated graph, without repetitions or omissions. Only C matrices with at least 19 edges are used.

There is one file `pN_K.proof` per order N and maximum degree K. In ascending file order of D, read one little-endian eight-byte unsigned length followed by that many bytes. The chunk consists of one tree per eligible C in file order. The verifier reconstructs eligibility from the two degree intervals and the regular root inequality in the note. It requires exact exhaustion of every chunk and of the file.

Each preorder node is one byte. Value 254 declares that a column cannot meet its degree bounds. Value 255 rejects a full assignment because of a vertex with fewer than 19 triangles. Otherwise the low nibble gives the index of the C vertex to expose next. The high nibble gives the number of children, saturated at 14. All-child coverage is checked by explicit enumeration in increasing mask order. A count of zero means that no legal mask exists. The verifier does not use the supplied count to choose which children to visit.

The generator proposes a next row using the remaining options after the pair tests. The verifier uses [links.rs](links.rs) to construct possible contacts by adding independent neighbours one at a time to each induced graph. It checks the whole partial graph for an independent set newly created by a row. Its treatment of the private graph and of partially exposed links is independent of the generator. The Lean file proves the regular root-selection inequality using ordered triples. The other graph reductions, parsers and branch coverage are separate from Lean.

## Optional regeneration

Use a fresh copy. The generator has no role in accepting a proof. On a compiler supporting C++20 and BMI2 instruction intrinsics, within `glue45/high`, use

```sh
c++ -O3 -std=c++20 -march=native -pthread ../census.cpp -o census
(cd .. && ./high/census)
c++ -O3 -std=c++20 -march=native -pthread privates.cpp -o privates
./privates
c++ -O3 -std=c++20 -march=native -pthread generate.cpp -o generate
./generate 6
```

Keep assertions active. The research runs used MSVC 2022 with AVX2. The C++ programs generate `r35.txt`, `privates.txt`, `parts.txt` and the eight proof files. Only the last nine are read by the local checker. The supplied [archive script](bundle.py) uses an explicit file list. Exploratory threshold-18 searches in the research directory are separate from this proof.
