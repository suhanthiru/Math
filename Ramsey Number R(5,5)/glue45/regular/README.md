# Local restrictions on a clean conference graph of order 45

[Five-page proof](../output/pdf/conference.pdf) · [LaTeX](../conference.tex) · [Lean proof](Moments.lean) · [First replay](single/checked.log) · [Second replay](multiple/verification.log)

This folder handles the case of a clean colouring on 45 vertices in which every edge belongs to ten monochromatic triangles. Equivalently, its red graph has strongly regular parameters (45,22,10,11). The complementary graph has the same parameters. A 22-regular graph need not satisfy the codegree condition.

* Every edge must be in at least 15 monochromatic fours. The note gives an exact sum-of-squares identity with this consequence.
* Every monochromatic triangle must extend to two, three or four monochromatic fours.
* At most two of the ten monochromatic triangles through an edge can extend just twice. There are at most 660 such triangles in the whole colouring.

Neither the existence of a clean conference graph nor the case of a larger own-colour codegree is decided.

## Replay

In this directory with PowerShell 7 and Rust installed, run

```powershell
.\replay.ps1 -Workers 4
```

The two checks are sequential. For only the smaller, first result add `-SingleOnly`. For negative controls add `-Challenge -Python "path/to/python.exe"`. For the Lean step add `-Lean "full/path/to/lean.exe"`. The Lean file was tested with Lean 4.8 without Mathlib. The Rust code uses only the standard library. On POSIX use the following commands.

```sh
cd single
rustc --edition=2021 -O -C overflow-checks=yes verify.rs -o verify
./verify single.cert
python3 -B challenge.py ./verify
cd ../multiple
rustc --edition=2021 -O -C overflow-checks=yes verify.rs -o verify
THREADS=4 ./verify
python3 -B challenge.py ./verify
cd ..
lean Moments.lean
```

Check the exit code of each command. Each proof checker must report VERIFIED. The second result uses the first. The separate `--trial` mode in the second checker reads only 375 of the private graphs and supplies no theorem. A full replay used under six minutes on the research machine, using six workers for the larger proof, with additional optimization `-C target-cpu=native`. Timing depends on hardware and load.

| Part | Initial cases | Nodes | Strict integer contradictions | Proof bytes |
| --- | ---: | ---: | ---: | ---: |
| single | 39,055 | 4,560,662 | 3,674,193 | 34,438,466 |
| multiple | 75,300 | 342,730,212 | 265,229,999 | 2,320,521,224 |

The negative tests remove a representative from either small catalogue, change a proof vector to zero, corrupt a field, truncate the proof or append data. See [single results](single/challenge.log) and [multiple results](multiple/challenge.log).

## Proof format and trust

Both proofs are ordered depth-first traversals. Bit 0 of an adjacency mask refers to vertex 0 and a set bit denotes red. The 11 private vertices come first in a graph. At the first stage the remaining order is the leaf, its unique neighbour and the eight vertices of P in the order on page 5. At the second stage the ten common vertices follow in catalogue order. The centre x is implicit. A branch adds a vertex with fixed red adjacency to earlier common vertices and the required number of private neighbours in increasing mask order. Rejected clique, degree and symmetry cases have no bytes. Neither program drops ties in a symmetry comparison.

The first stream begins with eight ASCII bytes `SINGLES1`. Other streams have no header. At a node surviving the elementary checks, read one byte. Zero means visit every eligible child. Values 2 through 16 give a bit width. Read one signed two's-complement integer of that width for each exposed vertex in order. Read the least significant bit first, packing coefficients consecutively with zero padding to the next byte. The verifier must obtain a strict contradiction by the inequality on page 3. Splitting at a full graph is invalid. The verifier also rejects unused data.

The single checker constructs the small cubic cases by considering each possible edge and explicitly checks the orbit of the marked triple. The multiple checker reads the two lists in `triple.rows` and independently regenerates their complete isomorphism classes by adding vertices. The generator used a downloaded private catalogue as a convenience. Its completeness is not a premise of the proof. The 13 parts of the multiple proof are named for their first zero-based private graph index. They cover [0,375) in pieces of 125 and [375,18825) in pieces of 1,845. Each contains all four common graphs in file order per private graph.

All final checks use signed 64-bit arithmetic with overflow checks enabled. The C++ searches use floating-point calculations to propose directions and check them with integers before writing. The Rust checks reconstruct the integer quadratic form from common-neighbour counts. They use neither the C++ proposal routine nor its matrix factorization. [Moments.lean](Moments.lean) checks the inequality for arbitrary integer weights in three blocks and the 15-edge result from the stated double counts. The graph interpretations, enumeration and binary parser remain outside Lean. The results use the classical small Ramsey number R(3,4) = 9.

## Optional regeneration

Use a separate extracted copy so the archived proofs remain intact. The small lists in `triple.rows` are input to the second generator and are audited in full by the checker. No other graph data is needed. The following C++20 commands generate the two streams.

```sh
cd single
c++ -O3 -std=c++20 generate.cpp -o generate
./generate single.cert
cd ../multiple
c++ -O3 -std=c++20 -pthread generate.cpp -o generate
./generate triple 3 0 375
./generate triple 10 375 18825
```

Thread counts in the last two commands determine file boundaries, so keep those arguments when regenerating. Floating-point choices of witnesses can vary with the platform. Recheck all output. Every accepted witness proves the same integer contradiction at the corresponding node. The authors of the [preceding Gram-factor work](https://rstation.ai/problems/ramsey_5_5/papers/7) and the [Goodman split](https://rstation.ai/r/ramsey_5_5/posts/1) are credited in the note. No claim of publication priority is intended.
