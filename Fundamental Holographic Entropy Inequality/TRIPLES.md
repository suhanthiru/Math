# The T8 triple test

The main counterexample is already proved. This test asks whether three additional realizable words and the nine fixed pins can suffice. The earlier pair test covered all 336,698,334,528 pairs with a witness for each pair. The known 19-word obstruction is minimal on the entire 648-word interval between O and A. Other intervals and arbitrary subsets are different problems. One failed triple confirmed independently would give the exact global minimum three. A complete pass raises the global lower bound to four. Neither outcome changes the facet proof.

## Why the computation covers all triples

Let b(x) be the pin-compatible label chosen by the program. The original doubled table only guides this choice. The labels here have 50 bits and the inputs have 38 weighted units. If the three labels already work there is nothing to prove. Otherwise at least one of the three pairs x,y conflicts. Pick a legal replacement pair a,c using a deterministic procedure with the smaller ID first. It is the same pair in both endpoint computations.

For any third word z, the triple a,c,b(z) is a witness unless at least one of the following inequalities holds.

* The distance from a to b(z) exceeds the input distance from x to z.
* The distance from c to b(z) exceeds the input distance from y to z.

Row x groups conflicts by the label a, scans every z for the first test and checks every exception directly. Row y covers the second test. These rows may reside on different nodes. The exceptions need only supply a valid assignment, which may differ from the selected pair witness. The last fallback exhausts allowed label triples by intersecting distance balls. Distances use XOR and hardware population count. The aggregate test counts all directed conflicts and checks that the symmetric fingerprints cancel. These fingerprints are diagnostics. Correctness follows from the deterministic repair order and complete row coverage.

The restricted right box has 10,435 compatible count labels, with a block encoded by prefix ones. For positive answers all exhibited labels are raw unit words. For a negative answer, folding any unit map into this box preserves pins and contracts distances. Count first, then for each disjoint pair subtract the smaller count from both. For nested supports transfer as much mass as possible from the smaller region to fill the larger. The first operation encodes the signed difference by its positive and negative parts. The second is the first after reflecting the larger coordinate. Each operation is nonexpansive and fixes the terminal words. Each strict change decreases total mass or, at equal mass, increases the mass weighted by support size. Sweeping until stationary therefore gives the required retraction. Any reported obstruction must still be checked separately.

## Inputs and small controls

Use 64-bit little-endian Linux with Python 3.11 or later, GCC or Clang, and the standard library. Run on a scheduled compute node. There is no random seed in the T8 search. The 200 synthetic comparisons use seed 82173. Use a fresh project directory with a shared tmp directory and compile once. On non-x86 platforms omit -mpopcnt.

~~~
sha256sum -c SHA256SUMS
mkdir -p tmp
cc -O3 -std=c17 -Wall -Wextra -mpopcnt -fPIC -shared code/triples.c -o tmp/triples.so
python3 -I -S verify_t8.py obstruction
python3 -I -S code/triples.py control
python3 -I -S code/triples.py prepare
sha256sum tmp/T8.triples
python3 -I -S code/triples.py run --oa --dir tmp/oa --save-preferred
python3 -I -S code/triples.py audit --oa --dir tmp/oa
python3 -I -S code/triple_review.py --oa --all --dir tmp/oa --receipt tmp/oa/row_0000_of_0001.json
~~~

The toy negative case has pins 0,15 mapping to 0,3. The words 1,3,7 cannot be labeled from {0,3}, since both unit edges would have to preserve the label and the end labels differ. Splitting into two unit bits permits the assignment 0,1,3. The 200 random decisions must agree with brute force. The packed data SHA-256 is c4917d80e211557757064644fe319977a4513b0e913f9c1d4e18a015389a8fc6. The O–A control covers 45,139,896 triples. Its first six aggregate counters must read 648, 419256, 630, 223, 966, 3395. The independent reviewer recomputes each control row in Python.

## Pilot, disjoint work and resumption

A suggested partition has 64 pieces. Shard j owns every index congruent to j modulo 64. There are 12,822 such rows per shard. Shard 0 can be run first with a cap. The cap is cumulative and the deliberately incomplete pilot exits 75. Keep its state. The worker writes one JSON receipt per shard, replacing it atomically after each completed batch. Never run two writers for one shard. The shared object and inputs must remain byte-identical until the audit.

~~~
python3 -I -S -u code/triples.py run --shards 64 --shard 0 --dir tmp/global --batch 32 --cap 256 --save-preferred --seconds 900
python3 -I -S code/triple_review.py --dir tmp/global --receipt tmp/global/row_0000_of_0064.json --limit 2
~~~

To continue the pilot or run another shard replace j with its integer ID, 0 through 63. Reuse the same command on interruption. Do not mix a different partition or binary with previous receipts. Wall-clock limits are checked between batches.

~~~
python3 -I -S -u code/triples.py run --shards 64 --shard "$j" --dir tmp/global --batch 64 --seconds 6600
python3 -I -S code/triples.py audit --shards 64 --dir tmp/global
~~~

Request one CPU, no GPU, 4 GiB RAM per worker, and 150 MiB of shared scratch plus logs. Use the pilot to estimate time before scaling. Start with a 20-minute pilot and a two-hour limit per worker. A timeout, killed process, memory limit, incomplete receipt, mismatched digest, compiler error or unexpected status establishes no bound.

Exit 0 from a worker covers only its own rows. Exit 2 with a stored failure gives a candidate. Use the following command with the actual receipt path before accepting a negative result. Retain the exact word IDs and masks. Confirm any negative again with the full raw-slot SAT encoder.

~~~
python3 -I -S code/triple_review.py --failure "$receipt"
~~~

For positive results return the complete receipt directory, preferred.bin, the audit and independent sample logs, job IDs, compiler version and flags, input and library hashes, peak memory and elapsed times. Run the Python reviewer on more receipts as needed. It checks all preferred labels against the pins and independently reconstructs the selected rows. Sampling is a cross-check only. The global conclusion requires all 820,608 rows and 87,182,490 directed conflicts. This covers 92,098,891,167,894,656 unordered triples by the argument above.
