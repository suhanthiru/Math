# A positive deficit costs at least eighteen

[Proof](../output/pdf/deficit.pdf) · [LaTeX](../deficit.tex)

Assume every vertex of the 45-vertex graph has degree 22 and that neither colour has a five-clique. With c the number of common neighbours in the colour of an edge, sum 10 − c over edges with c below ten. The sum is either zero, in which case every edge has c = 10, or at least 18.

The first seven pages of the note supply the mathematical reduction. There is no catalogue or network input. The proof of nonexistence for the residual signed matrices is by two finite enumerations. The archive is small because it contains complete enumeration programs. Successful replay requires running the programs. Totals alone do not certify a search.

## Recompute from this directory

Use a Rust compiler with integer square root support, a system linker, an assertions-enabled C++20 compiler, and Python 3.10 or newer. The programs are deterministic and single-threaded. There are no package dependencies. One example on Linux follows.

~~~sh
rustc --edition=2021 -O -C overflow-checks=yes support.rs -o paths
c++ -std=c++20 -O3 -UNDEBUG heavy.cpp -o heavy
python3 -B gap.py ./paths ./heavy
~~~

For Windows in a Visual Studio developer shell use

~~~powershell
rustc --edition=2021 -O -C overflow-checks=yes support.rs -o paths.exe
cl.exe /nologo /std:c++20 /O2 /EHsc heavy.cpp /Fe:heavy.exe
python -B gap.py .\paths.exe .\heavy.exe
~~~

A successful run prints `VERIFIED both full enumerations`. The Rust path-first program tests 13,357,652 completions, including the restricted nine-heavy branch. The C++ heavy-first program tests 7,805,304 completions with the nine-heavy case covered on page 6. Different orderings and symmetry choices retain different numbers of representatives. For each program, gap.py compares every printed row with its own reference log, checks the 24 required parameter pairs and tries five malformed summaries. Running it without arguments inspects the logs only.

The order of the residual matrix is at most 32. Each row has absolute sum at most 20. In Rust the six rank primes are less than 1.1 billion, so their intermediate products fit signed 64-bit integers. A single-prime rank lower bound can safely reject by (1) before computing all six ranks. In C++, the rank field has order 1009 and all determinant fields have order at most 4093. Products and differences during elimination are bounded by twice 4093 squared. Only a witnessed nonsquare modulo a prime is used. Failure to find a witness is fatal in either program.

## Lean and the third check

~~~sh
lean Support.lean
python3 -B signedcheck.py
~~~

The Lean 4.8 core-library file proves the indicated numerical implications, with their hypotheses explicit. It prints the dependencies of the main lemmas. The graph reduction, matrix algebra and program correctness remain separate proof obligations. The optional Python check is a third implementation for total deficit **at most sixteen**. It uses integer elimination and exact determinants on 112,661 completions, including an extra all-light case. The primary pair of checks covers the whole stated range.

The proof concerns regular colourings. It does not by itself reduce the published upper bound of 46.
