# Codegree-three joins at order 45

See [the mathematical note](../output/pdf/cross3.pdf). The notation uses red for the distinguished edge even if it was blue in the input. A clean colouring contains no monochromatic five-clique.

For an edge with three common red neighbours the private parts have 16 or 17 vertices. The exclusion for two degree-20 ends is in the separate [overlap proof](../README.md). The present replay covers the other two degree pairs only to the extent stated in the tables. It does not refute all degree-20/21 or degree-21/21 pairs.

## Replay

Use the directory structure in the zip. The core requirements are a recent stable Rust compiler with a system linker and Python 3.10+ with only the standard library. PowerShell 7 runs the combined script. Replace python by the executable path if necessary.

~~~powershell
.\replay3.ps1 -Workers 4 -Python python -Challenge
~~~

To check the splitting and unit rules in Lean supply a path with -Lean. The core-library proof was tested on Lean 4.8. Running all Python and Rust enumeration checks is independent of Lean. Do not interpret an earlier progress line as a completed proof. The whole run includes the seven-order catalogue check, the two-block diamond exclusion, the checks on the additional order-six words and the mixed cases. The final replay requires every subprocess to return success. The largest proof dictionary is several hundred megabytes. Use a 64-bit target with several GiB free.

On Unix, work in glue45/paley and run the following commands under a shell with error checks enabled.

~~~sh
set -eu
export THREADS=4
rustc --edition=2021 -O -C overflow-checks=yes verify7.rs -o replay7
rustc --edition=2021 -O -C overflow-checks=yes thin.rs -o replayD
rustc --edition=2021 -O -C overflow-checks=yes checkorbits.rs -o replayMix
./replay7
./replayD diamond.trees '4/31=doneD.all'
python3 -B challenge.py ./replay7 ./replayD
python3 -B challenge3.py ./replayD ./replayMix
python3 -B plan3.py --replay ./replayD ./replayMix
~~~

## Independent coverage

* verify7.rs and the [earlier replay](README.md) justify the word list and the six diamond exclusions. The word is an integer encoding the red graph. The number in a proof filename need not be the word.
* plan3.py reconstructs the two class lists from all.cert, tests the red-edge cutoffs and the remaining set, and passes the actual word to each Rust verifier. The nine equal-side cases here are separate from the twelve original minimum-codegree cases.
* thin.rs enumerates the order-six contacts on the unique order-17 block up to private relabelling. It covers the unordered pair set using the numerical filters and the closed proof trees.
* checkorbits.rs rebuilds the mixed lists from scratch. block16.rs reconstructs both order-16 types without assuming a published count. domain.rs makes the one-, two- and three-vertex restrictions on contact masks.
* thinboards.rs reads batches of at most 4,096 trees to bound memory use. As in the base checker localboards.rs, it checks both labelled halves of a neighbourhood proof, including the simultaneous action on the common vertices. The ID lookup requires an actual isomorphism after invariant tests.
* partial.rs verifies the binary trees directly using graph clique tests. Local trees use two hex digits per node, with ff for a contradiction. Whole trees use three, with fff for a contradiction. A branch position is a zero-based row-major index in the missing rectangle. rectangle2.rs handles the equal-size whole proofs. The mixed whole proof is checked with 16 by 17 positions. Trees with missing branches or unused suffixes fail.
* The secondary graph inventory and C++ discovery logs are not trusted by the replay. The only accepted logic is the finite enumeration and the verified coverage of every pair that reaches the tree tests.

## Discovering the proofs again

Use a separate copy so the verified proof files are preserved. Build the optional C++ programs as C++20 with AVX2, BMI2 and assertions enabled. The equal-size search uses joins.cpp, then whole.cpp for candidates left open. For example, to handle word 1465, file label 46, run

~~~sh
./joins 1 4095 1 0 proof 46
./whole 46 4 4095 0 extra46 proof46.open 1
./replayD proof46.trees '1465=extra46.all'
~~~

The mixed discovery uses the included b*.rows files as starting data. The verifier never reads them. For a single worker, word 104052 can be regenerated with

~~~sh
./orbs7 1 0 0 104052
./sidemix 104052 4095 1 0 trial r
./dualwhole 104052 1 4095 trial_0.open trial
./replayMix 104052 trial_0.trees trial.all
~~~

A cap can leave assignments open, and changing the number of workers can change the collection of local trees. Only a complete replay establishes an exclusion. The mixed raw pair tables can require substantial scratch space and are omitted from the archive.
