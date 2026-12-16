# One and two Paley blocks

[Proof and tables](../output/pdf/paleycase.pdf) · [LaTeX source](../paleycase.tex)

Every two disjoint (4,4) blocks of size 17 in a clean colouring satisfy the following restriction. If adjoining a disjoint set L to either block separately creates no blue four, then every four vertices of L span at most four red edges. For one block we classify all supplements of orders 1 through 7, up to isomorphism. These results require no large Ramsey graph catalogue.

## Replay

Run from this directory after extracting the archive. For the complete finite checks use a recent Rust compiler with its standard library. The optional corruption tests need standard-library Python 3.11 or later. Lean 4.8.0 suffices for the proof rules.

~~~powershell
.\replay.ps1 -Workers 4 -Challenge -Python python -Lean lean
~~~

The two Rust stages alone can be run on any suitable 64-bit machine from this directory.

~~~sh
rustc --edition=2021 -O -C overflow-checks=yes verify7.rs -o classcheck
./classcheck
rustc --edition=2021 -O -C overflow-checks=yes general.rs -o diamondcheck
./diamondcheck diamond.trees '4/31=doneD.all'
python3 -B challenge.py ./classcheck ./diamondcheck
lean Rectangle.lean
~~~

Require zero exit status. The first program should verify 91 witnesses and 41 minimal obstructions. The second should cover 400,390 surviving pairs, with 28,218 requiring the full rectangle. The last two commands should reject 12 corruptions and check the two theorems in Lean. Replay scripts use explicit process exit checks. The THREADS environment variable sets the number of workers for Rust. The last step in verifying a positive witness checks all edges via the exported graph6 line.

For a slower independent enumeration of the one-block table, run Python with the arguments -B again7.py, or add -SecondEnumeration to the PowerShell command. It builds the list by one-vertex extensions, uses integer bitsets and fixes translations alone. Its only auxiliary imports are fours.py, minimal.py and collect.py, which contain additional discovery routines outside this proof.

## What is certified

* The red word numbers bits in graph6 pair order, starting at bit zero. all.cert has rows Y n word followed by n blue contact masks in the fixed 17-set, or N n word. For Y the corresponding line of all.g6 encodes **blue** edges, with the block first. For N the check performs exhaustive search anew. All inherited cases are tested by actual induced subgraphs.
* local17.rs and ../common.rs establish the identification of a block by exhaustive enumeration. This avoids a dependence on a uniqueness citation. The only standard Ramsey bounds used in the two arguments are listed in the note.
* diamond.trees contains local contradictions. doneD.all contains full 17 by 17 crossing proofs. In localboards.rs and rectangle2.rs a split is a fixed-width hexadecimal variable index and the all-ones word is a leaf. partial.rs independently recomputes forced edges and contradictions without trusting the generator. The two sides of a split must both have valid proofs. The common position order must agree on the two sides when reusing a local proof.
* general.rs rebuilds every surviving pair and verifies coverage. For this result the exact argument 4/31=doneD.all matters. The code's additional order-six case has a stronger degree test for a different problem. That test is disabled for the diamond.
* Rectangle.lean establishes the graph inference rules for partial assignments and binary proof trees. The executable coverage enumeration, bridge from bytes to proof objects and graph classification are outside this formalisation.

## Discovery

For regeneration in a separate working copy, compile subset.cpp, orbits.cpp and sharp.cpp as C++20 with optimisation and AVX2 enabled. Use the supplied headers. The diamond commands are

~~~sh
./subset 4 31 1001 diamond 1
./orbits 4 31 diam diamond.open
./sharp 31 6 65535 0 doneD diam.todo 0 4 2
~~~

Only the proof checks determine validity. Caps in the discovery programs can leave open cases, and search order and tree order may vary. A change to any dictionary calls for a fresh replay. The labelled pairs and proofs on disk are local to the stated two-block problem. In particular this work does not settle the order-45 question.
