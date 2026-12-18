# Alternating discrepancy cycles on 45 vertices

[Cycle proof](../output/pdf/cycles.pdf) · [Deficit proof](../output/pdf/deficit.pdf) · [Deficit replay](GAP.md)

In a clean 22-regular colouring on 45 vertices, define each vertex's shortfall by summing the positive parts of ten minus the codegree over its incident edges. Unless every edge has codegree ten, at least one vertex has shortfall at least two. If the minimum codegree is nine, the edges of codegree nine cannot form a matching. These are conditional restrictions.

## Run from ten/

This archive contains both proofs. First follow GAP.md for the total shortfall. The additional finite proof comprises one small graph inventory and a search on ten weighted rows. The two calculations use no external data.

~~~sh
c++ -std=c++20 -O3 -UNDEBUG halves.cpp -o halves
rustc --edition=2021 -O -C overflow-checks=yes circles.rs -o circles
python3 -B cycles.py ./halves ./circles
~~~

In a Visual Studio developer shell on Windows the corresponding commands are

~~~powershell
cl.exe /nologo /std:c++20 /O2 /EHsc halves.cpp /Fe:halves.exe
rustc --edition=2021 -O -C overflow-checks=yes circles.rs -o circles.exe
python -B cycles.py .\halves.exe .\circles.exe
~~~

Use Python 3.10 or newer and a C++20 compiler with assertions enabled. The searches are deterministic and single-threaded. The replay checks the logs for completeness, tries nine damaged summaries, reruns the programs, and compares each count. There is no positive result unless all three programs run successfully. The mathematical arguments on pages 1–7 are required for the interpretation of the finite checks.

* singles.py generates the degree-five graphs on vertices with prescribed signs by first choosing their within-sign graphs. It compares the entire surviving list to the claimed family. circles.rs independently adds symmetric rows without requiring the even-degree property.
* halves.cpp chooses a representative with b(0,j) = 0 for each j and searches 64 orientations for each cycle type. In each row y marks the red uniform contacts to cells, x the red singleton contacts. At every level adjacent tied singleton columns must remain lexicographically ordered.
* circles.rs instead uses the parity normalization on page 7, stores signed quotient rows, computes integer scalar products directly and chooses the next row dynamically. It only sorts the five singletons using the initial row. The two ten-row problems have 8,728,190 and 8,914,470 compatible row pairs across the 45 pairs of positions.

For rows in the ten tested positions the omitted vertices and untested equations can only remove solutions. Neither program imposes a cap on a branch. The included log files are regression tests, and a fresh run is the exclusion check.
