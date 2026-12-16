# Two 24-vertex neighbourhoods in a clean colouring

[Four-page note](output/pdf/overlap.pdf) · [LaTeX](overlap.tex) · [Overlap 7 replay](verify.log) · [Overlap 8 replay](next/verify3.log) · [Lean](Gluing.lean)

**Result.** If a red edge joins two vertices of blue degree 24 in a red–blue colouring without a monochromatic five, they have at least nine common blue neighbours. Both colours may be exchanged. We use the [published count of (4,5,24) graphs, Theorem 2.1](https://arxiv.org/pdf/1703.08768) and standard small Ramsey numbers. No completeness hypothesis about the order-42 graphs is needed.

For a clean colouring of order n ≥ 43, every edge has at least n − 42 common neighbours in its own colour. If both endpoints have degree n − 25 in that colour, the lower bound is n − 41. In particular, at order 45 codegree two is impossible, and codegree three is impossible for the 20–20 endpoint pair. Codegree three can still have endpoint degrees 20–21 or 21–21 under these results. They do not settle [the global bound](https://arxiv.org/abs/2409.15709).

## How to audit the result

Extract the archive with the `upper` and `glue45` directories side by side. The original research folder already has this layout. Start in `glue45`. Both Rust checkers use only the standard library and read exactly two input files each. The C++ programs, the CSV tables and all reported counts can be treated as untrusted. The checkers reconstruct coverage and fail on an uncovered case. The counts are checked as additional regression tests. Only a complete successful exit with the final VERIFIED line counts as acceptance.

On Windows with PowerShell 7 and Rust on PATH, run

```powershell
.\replay.ps1 -Workers 4
```

Use `-MinimumOnly` to recheck the original twelve classes first. For six mutation tests add `-Challenge -Python "path/to/python.exe"`. The optional `-Lean "path/to/lean.exe"` checks the formal part. This project used Rust 1.97, Python 3.12 and Lean 4.8 without Mathlib.

On a POSIX system, or with suitable executable names on Windows, the complete computational proof is

```sh
export THREADS=4
rustc --edition=2021 -O -C overflow-checks=yes verify.rs -o verify
./verify ../upper/r45_24.g6 min.trees
rustc --edition=2021 -O -C overflow-checks=yes next/verify3.rs -o verify3
./verify3 ../upper/r45_24.g6 next/all.trees
```

The checks took roughly half a minute and five minutes respectively on the research machine with five or six workers and an additional `-C target-cpu=native`. Timings depend on CPU and competing workloads. The standalone `--trees`, `--census` and `--counts` modes, where available, omit parts of the proof. For the first six negative controls run `python3 -B challenge.py ./verify ../upper/r45_24.g6 min.trees`. [Challenge transcript](challenge.log). The second check has a separate test which removes precisely the final two trees, as described below.

## What is covered

| Common blue neighbours | Marked records | Types after degree, pair and triangle tests | Surviving alignments checked | Trees | Nodes |
| --- | ---: | ---: | ---: | ---: | ---: |
| 7 | 192,585 | 11 | 6,529,833 | 25,401 | 1,446,763 |
| 8 | 3,656,803 | 193 | 212,134,563 | 528,229 | 17,336,483 |

In the seven-vertex case, the twelve earlier types are 6, 9, 10, 11, 12, 13, 14, 15, 17, 19, 22 and 23 in [shapes.csv](../upper/shapes.csv). The red triangle bound removes all four alignments of type 23. Every other surviving alignment maps to a checked proof. The [per-type table](verify.log) gives counts before and after the triangle bound, including the stronger edge-count thresholds for orders 44 and 45.

The eight-vertex checker starts with 464,706,080,886 marked alignments, including repetitions under automorphisms. Its enumeration omits the generator's density cutoff and obtains the same final alignments by count. Every alignment reaching the proof test is independently checked against the proof dictionary. The Rust enumeration branches by deleting vertices or forcing all seven remaining blue neighbours of a selected vertex of residual degree seven. The C++ enumeration uses a pivot and chooses the two colour classes.

For both cases the verifier parses [McKay's raw graph6 file](https://users.cecs.anu.edu.au/~bdm/data/r45_24.g6), checks all records are valid and pairwise nonisomorphic, then uses the published census theorem. It enumerates marks in all records, including distinct markings of one representative. It exhausts isomorphisms of the shared graph, including when both records agree. The proof of coverage and the endpoint exchange symmetry are on pages 1–3 of the note.

## Certificate specification

Each ASCII line consists of decimal integers m, x, y, then m + x red adjacency masks of the left side, m + y masks of the right side, and a single hexadecimal proof word. Bit j in mask i is the red incidence of i with j, with indices starting at zero. The first m vertices on both sides are the same ordered vertices. The x and y remaining vertices are private. Input matrices must be symmetric, loopless, and agree on the overlap.

For a chosen common vertex z, the board is its red neighbourhood in the graph retained after deleting the common red neighbours of the original pair. All x times y crossing pairs are independent variables, numbered i times y plus j for private indices i and j. Every red four would give a red five with z, and blue fives are already forbidden. A certificate may use a different z in every alignment. The selected clauses are part of the full gluing instance. Their refutation rules out every possible completion of the other edges.

Each hexadecimal byte is a preorder tree node. Values below 255 name a variable with its blue child first and red child second. FF is a leaf. [boards.rs](boards.rs) reconstructs the constraints by scanning every four- and five-subset and propagates units afresh at each leaf. Every leaf must conflict. [common.rs](common.rs) checks exact pointwise-rooted isomorphism after hashing. All reorderings of the shared vertices are applied simultaneously on both sides. See [records.rs](records.rs) and [matchings.rs](matchings.rs) for the seven-vertex coverage proof, and [cores.rs](next/cores.rs), [records8.rs](next/records8.rs) and [match8.rs](next/match8.rs) for the eight-vertex proof.

The Lean file proves the neighbourhood and deletion implications plus soundness of conflict, forced assignment and splitting. It assumes the active rows express necessary constraints. The catalogue, parser, search and finite coverage checks are outside Lean. See [axiom report](lean.log).

## Regenerate the proofs from the census

These optional steps require a C++20 compiler with assertions enabled. The recorded run used MSVC 2022 with optimization and AVX2. The following equivalent commands use a POSIX shell. Start in `glue45` and choose a fresh output directory for temporary per-type files. The generator's binary `marks.bin` is local scratch for one compiler and platform, and is never consumed by a verifier.

```sh
c++ -O3 -std=c++20 generate.cpp -o generate
./generate fresh 8191 248
./verify ../upper/r45_24.g6 fresh.trees
cd next
c++ -O3 -std=c++20 -pthread scan.cpp -o scan
c++ -O3 -std=c++20 -pthread full.cpp -o full
c++ -O3 -std=c++20 -pthread finish.cpp -o finish
./scan 5 > types.log
mkdir -p proofs
./full 7 1 8191 1 511 proofs/s 242 > full.log || test "$?" = 1
python3 -B merge.py proofs
./finish residue.txt extra.trees
python3 -B pack.py
../verify3 ../../upper/r45_24.g6 all.trees
```

For overlap seven the generator also uses the included marked tables in `upper/`. Their original generation and validation commands, from the parent directory, are `node upper/scan.js` and `node upper/verify.js`. The proof checker needs neither table.

For overlap eight, the search cap is 8,191 nodes per attempted local board in the first pass. Sampling is disabled by the second argument 1. The first pass returns status 1 if anything remains open, including the eight expected [residual alignments](next/residue.txt). It uses only boards with at least two shared vertices and at least 21 vertices overall. That pass gives 560,483 trees, of which 528,227 are byte-distinct before the final two. [finish.cpp](next/finish.cpp) tries the smaller boards as well, producing two trees of 53 nodes for all eight cases. [Final pass](next/finish.log). A cap or an open case supplies no exclusion. The last Rust command is essential for validating the full output.

To repeat the second negative test, run the last command with `pair.trees` in place of `all.trees` after merging. It must fail with an uncovered alignment. The same file is obtained by dropping the last two lines of the distributed `all.trees`. The supplied proof files need not be overwritten during a normal verification. Regeneration is intended for a separate extracted copy.

The LaTeX note builds with two passes of `pdflatex -halt-on-error overlap.tex`. The replay ZIP omits executables, confidential correspondence, temporary files and exploratory searches. From its extracted root, `sha256sum -c SHA256SUMS` verifies the payload.
