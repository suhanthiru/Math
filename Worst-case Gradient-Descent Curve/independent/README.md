# Second proof of the final gradient bound

This folder stands on its own. The [note](note/verification.pdf) gives the mathematical argument and a stress test. The [types](results/types.txt) give the expanded statements read by an external type checker. The two named goals are exactly the same definitions used in the separate referee audit. **No submitted Lean module is used here.** This is a different derivation within the same AI-assisted collaboration. The balance idea, the first five interface and equivalence files, and the mathematical question are shared. It is neither an independent human report nor a priority determination.

## Read the target first

Compare [Definition 1 on page 5](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=5), the [initial radius](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=3), the [update](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=17) and [Conjecture 3 on page 22](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=22) with [AuditSource.lean](lean/AuditSource.lean#L15). In particular, read the bodies of `Smooth`, `rhs`, `Claim`, `Outcomes` and `Tight`. Check all quantifiers before trusting the theorem names.

* `CheckGD.all_runs : Referee.Source.Claim` starts with a proper closed convex epigraph in finite dimension, a subgradient condition, the shifted convexity condition and a minimizer. It derives an everywhere finite differentiable representative before it quantifies over sequences. The estimate is for the norm at the point obtained after N updates, with step h/L and initial distance at most R.
* `CheckGD.attained : Referee.Source.Tight` proves an attained maximum in every positive dimension, including zero radius and zero steps. `CheckGD.prescribed` proves the exact maximum with both points prescribed, using their actual distance, even in dimension zero.
* Here 0 ≤ μ < L < ∞, 0 ≤ h ≤ 2 and N ≥ 0. The expression uses an integer negative exponent wherever defined. At μ = 0 it uses THG's stated limit. At 1 − hμ/L = 0 and N > 0 its first term is zero by continuity. Zeroth powers are one. No extension to nonsmooth objectives is intended. The first audit separately treats equal curvature.
* The two implementations of the upper bound differ. [Dyadic.lean](lean/Dyadic.lean) proves both quadratic models by midpoint iteration. [Sample.lean](lean/Sample.lean) uses a completed square. [JetAlgebra.lean](lean/JetAlgebra.lean) through [FiniteEstimate.lean](lean/FiniteEstimate.lean) prove the finite estimate by a recurrence with two scalars and a vector. [DirectUpper.lean](lean/DirectUpper.lean) returns to the original units. [AuditRadial.lean](lean/AuditRadial.lean) and [AuditRays.lean](lean/AuditRays.lean) give the lower construction by projection onto a ball. [Independent.lean](lean/Independent.lean) combines them.
* The main proof is independent of the tests of weakened assumptions. The formal `CheckGD.cycle` uses just a directed cycle, sharp at h = 2. [DirectedTests.lean](lean/DirectedTests.lean) proves that deleting just the terminal-to-minimizer edge can invalidate the bound in dimension one whenever the first term is active and p > 0. The appendix to the note resolves the **reverse** deletion question. Its proof is algebraic, with an exact finite coefficient certificate and separate diagnostic tests. It is outside the two Lean goals.

## Fast reproduction

Use Python 3.12 with assertions enabled. Only its standard library is required for the following checks. Run from the extracted `THG-independent` directory. In another layout, adjust only the paths to the external files.

```text
python -B -I -S tests/package.py
python -B -I -S tests/consistency.py
```

The first command verifies the payload manifest. To compare every ZIP member as well, add `--zip ../THG-independent.zip` with the path to the actual archive. The second checks the source hashes in the build transcript, the types, the verification logs, the coefficient lists and the exact tests. Optionally pass `--referee ../THG-referee-audit` to compare the five shared source files and the frozen target digest with the first audit. The manifest was made on Windows, so preserve file bytes on extraction.

### What the exact checks establish

* [algebra.py](tests/algebra.py) checks the local identities as polynomials in the parameters and data over the rationals by direct expansion. It also checks that the wrong cross-term sign fails.
* [stress.py](tests/stress.py) tests 543 parameter triples. The [results](results/stress.json) count 1,101 directly evaluated examples, 54,589 scaled interpolation comparisons, 35 rational switch brackets, 2,430 polarization rows, 138 examples missing an outgoing row and 227 examples failing a single terminal edge. A row is a single ordered comparison or parameter probe as specified by the script. No numerical tolerance is used. None of the deliberately incomplete arrays is presented as an admissible trajectory for the original problem.
* [weights.py](tests/weights.py) expands twelve polynomial differences over the integers for the four inequalities in the appendix. This is part of the proof. [reconstruct.py](tests/reconstruct.py) independently evaluates the rational formulas and recovers the same coefficients by interpolation. The complete [tables](results/weights.json) give the powers of x, y, z and the nonzero coefficient in that order. Keys R1 to R3 denote the regions, followed by the position in the four-component inequality. There are 21,961 nonzero coefficients. Every one is positive.
* [deletion.py](tests/deletion.py) proves the local one-step identities by polynomial expansion and checks the [planar violation](results/deletion.json) exactly. It also tests the complete redistributed sum on arbitrary rational data. An explicit remainder is included away from balance in these diagnostic tests. The note gives the proof for all horizons.

To run the components separately, use

```text
python -B -I -S tests/algebra.py
python -B -I -S tests/stress.py
python -B -I -S tests/weights.py --check results/weights.json
python -B -I -S tests/reconstruct.py results/weights.json
python -B -I -S tests/deletion.py
```

## Replay the proof terms without Lean

The companion file `THG-independent-proof.ndjson.gz` is a local verification aid. It contains the terms from Lean, the libraries, the five statement files and the second proof. It contains no executable. Keep it with the ZIP if exact term replay without a source rebuild is needed. The file is deliberately separate from the source archive.

Use Python and [Nanoda 0.4.33](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25). To obtain the same checker with Cargo, from the extracted folder run

```text
cargo install --git https://github.com/ammkrn/nanoda_lib --rev 7aa17cf6d5aca6a298db935f5a317076db2d1e25 --locked --root work/checker --jobs 2 --bin nanoda_bin
```

On Windows append `.exe` to executable paths in the commands below. Supply a **new** output directory and allow at least 600 MB of free space for the original and two modified copies. If a checker is already available, replace its path in these commands.

```text
python -B -I -S tests/freeze.py ../THG-independent-proof.ndjson.gz
python -B -I -S tests/verify.py ../THG-independent-proof.ndjson.gz offline --checker work/checker/bin/nanoda_bin
python -B -I -S tests/consistency.py --replay offline
```

[verify.py](tests/verify.py) also accepts a raw stream named `independent.ndjson`. It checks the 91,896,972-byte prefix against the SHA-256 digest of the separately compiled statement, then verifies closed theorem types, a dependency graph and the accepted axiom set. Nanoda checks 27,568 declarations for 72 named theorems. In two altered copies it must reject the proposition in place of the upper proof and the upper theorem type attached to the attainment proof. These are controls for type checking. They do not test the translation from mathematics.

[dependencies.py](tests/dependencies.py) follows all type and body references, projections, constructor types and recursor rules. It groups inductive blocks together. No declaration in the submission namespace occurs. No missing term reference is accepted. The 977 names listed under `unreferenced_group_names` in the [full result](results/summary.json) occur only in definition-group metadata. They are accounted for separately. The upper theorem has no dependence on a radial lemma, and the radial construction has no dependence on an upper lemma. The two closed proofs use only `Classical.choice`, `propext` and `Quot.sound`.

## Rebuild from source

Tested with Lean 4.24.0 at commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, and the [dependency inventory](results/inventory.json). Use fresh directories. For instance, if Git and Elan are available, from this directory run

```text
git clone --branch v4.24.0 --depth 1 https://github.com/leanprover-community/mathlib4.git work/mathlib
cd work/mathlib
git rev-parse HEAD
lake exe cache get
cd ../..
python -B -I -S tests/build.py clean --mathlib work/mathlib
```

Check the printed revision against the inventory. To use a compiled checkout elsewhere, supply its root to `--mathlib`. In a sibling package layout, additionally pass `--packages PATH_TO_PACKAGES`. The CLI package did not need a compiled library for the modules used here. The build uses an isolated search path with the new directory and the pinned library roots. It compiles all 19 sources and checks the Lean version, declaration inputs, output diagnostics and reported axioms. The toolchain file is included.

For the export phase, obtain [lean4export v4.24.0](https://github.com/leanprover/lean4export/tree/v4.24.0) at `f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd` and the checker above. The export is in format 3.1.0. Allow at least 1 GB of additional workspace.

```text
git clone --depth 1 --branch v4.24.0 https://github.com/leanprover/lean4export.git work/lean4export
cd work/lean4export
lake build lean4export
cd ../..
python -B -I -S tests/build.py clean --mathlib work/mathlib --exports-only --exporter work/lean4export/.lake/build/bin/lean4export --checker work/checker/bin/nanoda_bin
python -B -I -S tests/consistency.py --replay clean/verification
```

A single invocation of the build driver with both binary paths and without `--exports-only` runs all stages in a new directory. This is how the archived [transcript](results/build.txt) was generated. The driver exports the target first. The combined export begins with the exact same bytes, verified by direct comparison and the frozen prefix digest. The graph checks are syntactic. The external checker separately checks the proof terms. [Stream digests](results/digest.json) record both the compressed and uncompressed versions. Source hashes and export-byte comparisons are deliberately strict. A change in toolchain, serialization or source line endings deserves investigation before equating runs. The original audit used a different proof and has a different total declaration count. Do not add the counts.

## Rebuild the note and archive

Run from the extracted folder. Tectonic may need access to its TeX bundle on the first run. Rebuilding a PDF can change its file hash even if the typeset pages agree. The second command constructs a new source archive and recalculates the manifest. For checking an existing archive, use the first two commands under Fast reproduction above.

```text
tectonic note/verification.tex
python -B -I -S tests/package.py --build ../THG-independent-rebuilt.zip
```

To recreate a compressed stream after a matching source build, select a new output file.

```text
python -B -I -S tests/freeze.py ../proof-copy.ndjson.gz --from-build clean
```
