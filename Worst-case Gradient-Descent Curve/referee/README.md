# Referee audit of THG Conjecture 3

**Verdict as of 15 December 2026 — minor revision.** I found no mathematical defect in the main proof. The independent translations check the literal function class and gradient iteration, and the original theorem yields the attained bound on the intended domain. Read [the report](report/referee.pdf), especially pp. 2–3 for the target, p. 14 for the scope of Lean, and p. 16 for suggested revisions. Pages 17–18 give the one-step proximal gap test. Page 19 proves the distinction between Lipschitz gradients and differentiable gradients. The [patch](report/clarifications.patch) is optional and unapplied.

The [companion note](report/locality.pdf) asks which interpolation tests the argument needs. For every horizon of at least three and every `0 ≤ μ/L < 1`, a planar counterexample to a **weakened** test exists near the positive switch. It fails exactly the inequalities with index pair `(0,j)` for `2 ≤ j ≤ N`. Those inequalities are part of THG, so the example is inadmissible for the original problem. For one or two updates, and for scalar data at every horizon, adjacent pairs and the minimizer already suffice. See also the [formal obstruction](lean/AuditOmission.lean), the [exact rational examples](results/locality.json) and the [dual weight checks](results/dual_rows.json).

A separate [single-inequality test](lean/AuditSingle.lean) needs just one omission to cross the bound. At `h = 3/2, N = 3`, one integer table works for every `16/125 ≤ μ/L ≤ 5/39`. Only `Q(3,1)` is negative. This interval contains the actual branch change. The [exact checks](results/single_edge.json) also cover the rectangle of steps within `2^(-18)` of `3/2`. See p. 5 of the companion. No admissible trajectory violates the conjectured target here.

On this rectangle there is a [complete three-step classification](report/locality.pdf#page=10). For dimension at least two, retain all comparisons with the minimizer and both directions for every consecutive pair. Among the six remaining comparisons one needs `Q(3,1)` and at least one of `Q(0,2)` and `Q(0,3)`. These conditions are sufficient in every dimension, with two independently checked [polynomial certificates](results/sparse_weights.json). Thus 24 of the 64 choices suffice and 40 fail in dimension at least two. These are facts about the interpolation proof under deletions. The classification uses exact computation outside Lean.

This is an adversarial second pass in the same AI-assisted collaboration. The main proof still comes from the submission. A clean build, separate arithmetic, a different coefficient argument and a second type checker address different risks. No tool can certify priority or remove the need to assess the translation against the printed mathematics. Nobody was contacted.

## Version and references

The review is pinned to `THG-Conjecture-3.zip` with SHA-256

```text
e334a5a897788da199008777f585c7ad299c2905d00e55cd95a7aaecb0bde121
```

The archive has 201 payloads and one manifest. Its 16-page manuscript has SHA-256 `7d5eba28b67851f7265bf2d0d53d855d87a64e651e89c4050e9476e1f8e32b86`. Keep an unmodified copy for replay. Neither the submission nor third-party PDFs or binaries are bundled here.

- [Taylor, Hendrickx and Glineur, author manuscript](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf) has the [distance condition](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=3), [extended-valued Definition 1](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=5), [gradient method](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=17) and [Conjecture 3](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=22). Its separate printed lower estimate for the minimizing step has an apparent missing factor.
- [Chikhi, v2](https://arxiv.org/abs/2609.13765v2) proves the optimal convex step and value. [Jones, revision 1347881](https://github.com/JD-Jones-ASES/thg-gradient-curve/tree/134788107eb28be0459555383a482a350bc953a4) covers the convex curve. [Liu, Appendix A.1](https://arxiv.org/pdf/2612.21818#page=12) also gives the convex first branch by rescaling.
- [Kim, Theorems 1.3 and 1.5](https://arxiv.org/pdf/2412.04427v2#page=3) and [Rotaru, Glineur and Patrinos, Theorems 2.2 and 2.3](https://arxiv.org/pdf/2406.17506v2#page=8) imply the even-horizon result by splitting at the midpoint. See pp. 15–16 for the endpoint qualifications and other references.

## Read the target without the submitted proof

The [line-by-line guide](target.md) compares each source condition with the Lean text and the compiled declarations. It also explains why the apparently stronger hypotheses of the submitted theorem are available.

1. [AuditTarget](lean/AuditTarget.lean) defines the effective domain, supporting vectors, an explicit sequence of gradient updates and the formula with the integer exponent `-(N : ℤ)`. The upper bound allows dimension zero. Sharpness uses positive dimension.
2. [AuditDomain](lean/AuditDomain.lean) proves full domain and genuine Fréchet gradients given a minimizer. [AuditEquiv](lean/AuditEquiv.lean) proves both inclusions of attainable sets and nonvanishing of the regular denominator. [AuditRate](lean/AuditRate.lean) proves the polynomial form, positivity and the zero-update reduction.
3. [AuditSource](lean/AuditSource.lean) encodes the original codomain directly as `WithTop ℝ`. Its `Claim` requires all admissible objectives to be finite and differentiable and every valid run to obey the norm bound. Its `Tight` requires an attained maximum for each positive dimension. Convexity is tested on epigraphs. The helper `value` assigns zero to infinity for an intermediate representation. The proof establishes that the original objective equals the real function at every point.
4. [AuditSolution](lean/AuditSolution.lean), [AuditFull](lean/AuditFull.lean) and [AuditSourceProof](lean/AuditSourceProof.lean) connect the targets to `THG.textbook`. The first also proves `Referee.printed` with the literal fraction on its regular domain. The last proves `Referee.Source.claim_checked` and `Referee.Source.tight_checked` for all nonnegative iteration counts, including the zero-exponent convention. Compare the [external checker's printout](results/types-final.txt).

The class allows any Lipschitz constant at most L and any strong convexity modulus at least μ. The prescribed radius refers to a given minimizer. At μ = 0 the smooth limit is explicit in THG. At 1 − hμ/L = 0 the original expression needs a convention for N > 0. The first branch is assigned its continuous value zero. Equal curvatures and the nonzero real Hilbert-space extension are extra results.

## Reproduce the exact arithmetic

Run the commands from this directory. Set the archive path to the actual location. The distribution ZIP extracts into `THG-referee-audit/`. A path such as `../THG-Conjecture-3.zip` works if that file sits beside the extracted folder. Use a fresh directory named `work`. The checks use assertions, so do not pass `-O` or set `PYTHONOPTIMIZE`.

```text
python -S tests/package.py
python -S tests/weak_data.py results/weak_data.json
python -S tests/geometry.py
python -S tests/smoothing.py
python -m pip install -r requirements.txt
python tests/reproduce.py ../THG-Conjecture-3.zip work
```

CPython 3.12.14 was used. The first four commands use the standard library only. The last command verifies the pinned submission, extracts a clean copy and regenerates the exact JSON results. It stops on any mismatch. Each test's standard output is recorded under `work/`. The review scripts read submitted data without importing submitted Python code. To compare an existing unmodified checkout, run `python -S tests/integrity.py ../THG-Conjecture-3.zip --live PATH_TO_CHECKOUT`.

| Script | What it checks |
| --- | --- |
| `generate_sparse.py` | Two tables of integer numerators obtained from 140 rational linear systems |
| `sparse.py` | Polynomial balance and kernel identities, 34 uniform positivity proofs and the second obstruction on the entire rectangle |
| `sparse_grid.py` | Alternative interpolation formula, exact polarization and basis change, 6,300 scalar signs and all principal minors of 450 coefficient matrices |
| `sparse_controls.py` | Five invalid tables, including balanced tables with correct null directions but negative determinants |
| `single_edge.py` | One indispensable directed comparison. Two equivalent slack formulas, exact interval and rectangle, two further tables |
| `locality.py` | 16 symbolic identities and 11,410 rational ordered slacks at both ends of 49 brackets, including the negative signs of exactly the omitted inequalities |
| `midpoint.py` | 11 further symbolic identities for adjacent tests, including the two midpoint bounds and the matrix determinant |
| `dual_rows.py` | 96 necessary scalar row equations and the forced lower bound on the total weight of the omitted comparisons in ten sharp certificates at positive balance |
| `local_identities.py` | 80 symbolic identities, including the alternative coefficient proof |
| `independent_grid.py` | 678 rows and 16 individual rational files, with overlap. Two slack assemblies, balance, complementarity, and PSD via exact characteristic polynomials |
| `independent_algebraic.py` | 33 files including 19 with irrational roots. Sturm–Tarski signs, polarization and primal data |
| `independent_records.py` | The five largest apparent violations, exact restricted ranks and the nonconstant primitive example |
| `weak_data.py` | A planar table and five positive definite Gram witnesses against weakened interpolation. Each fails the full test |
| `polytope_stress.py` | Exact convex objectives up to dimension 37, including 48 switch brackets and primitive schedules |
| `figures.py` | Rounding enclosures for all plotted branch and region vertices, the four mixed iterates, both marked pairs, and the exact contact polygon |
| `geometry.py` | Projection variational inequalities, contact geometry and extra samples |
| `gap.py` | The supplementary one-update proximal gap proof, including algebraic ties |
| `negative_controls.py` | Nine exact corruptions including an indefinite matrix with positive diagonal and a spurious square that vanishes on the extremizer |
| `smoothing.py` | 876 strict first-branch trajectories, with integer-square-root enclosures for each radical |

### Three-step certificates

These four commands need only Python. The generator does not read supplied multipliers. The other three commands use the newly generated file. The default for `--weights` is the [archived table](results/sparse_weights.json).

```text
python -I -S tests/generate_sparse.py --out weights.json
python -I -S tests/sparse.py --weights weights.json
python -I -S tests/sparse_grid.py --weights weights.json
python -I -S -B tests/sparse_controls.py --weights weights.json
```

The [first check](results/sparse.json) proves positivity by bounding nonconstant coefficients after a change of variables. The [second](results/sparse_grid.json) uses a different form of the slack and evaluates polynomials on an unisolvent integer grid. The grid determines identities and coefficients exactly. It is unrelated to sampling the parameter rectangle. See pp. 10–12 of the [companion](report/locality.pdf#page=10). In particular the bound is uniform across the switch. The [negative controls](results/sparse_controls.json) include a corruption invisible at the central step and another invisible to all proper principal minors at the stated endpoint.

### Optional search history

The floating-point suggestions are in [numerical-only.json](results/numerical-only.json). They play no role in the proof. Use `python -S tests/weak_data.py work/recovered.json --reconstruct results/numerical-only.json` to reconstruct rational Gram witnesses. The planar search also used a final adjustment of the function values to small integers. The exact table and its checks are contained in `weak_data.py` and the Lean file [EdgeWitness](lean/EdgeWitness.lean). Neither the table nor the five matrices are counterexamples to THG.

To repeat the numerical search, the tested packages were cvxpy 1.9.4, clarabel 0.11.1, numpy 2.5.5 and scipy 1.18.1. Solver output can vary.

```text
python tests/search_relaxations.py work/suggestions.json
python tests/search_plane.py work/suggestions.json
python -S tests/weak_data.py work/recovered-from-search.json --reconstruct work/suggestions.json
```

The [second set of numerical suggestions](results/single-numerical-only.json) concerns the single directed omission on p. 5 of the companion note. The search starts from an SDP with that pair removed, fits a plane and rotates and rounds the coordinates. It solves the difference inequalities for the integer values by repeated longest-path updates. Run either the recovery or the full search with the numerical packages listed above. The second command writes a new suggestion file. The third command verifies the archived tables without those packages.

```text
python tests/search_single.py results/single-numerical-only.json
python tests/search_single.py work/one-pair.json --solve
python -S tests/single_edge.py
```

## Reproduce the Lean audit

The scripts use only the Python standard library here. The primary check uses the submitted source and 19 review modules. A separate check uses eight review modules, five of which are also in the primary check. The union has 22 review modules. Tested with **Lean 4.24.0** at commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and **mathlib** at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. [The library inventory](results/inventory.json) gives all nine revisions. The optional Cli package did not need a compiled library for these imports.

Use the extracted directory from the previous step. Make the exact Lean toolchain available on PATH. For example, if using Elan with the supplied `lean-toolchain`, run the following in a fresh directory. The Lake step needs access to the dependencies and their caches. Keep the manifest pinned.

```text
cd work/THG-Conjecture-3/lean
lake exe cache get
cd ../../..
python -S tests/lean_suite.py work --stage check
python -S tests/lean_suite.py work --stage lean
```

Alternatively, use an independent matching checkout of mathlib with its own compiled dependencies. Pass `--mathlib ABSOLUTE_MATHLIB_ROOT` on each driver call. The default in this mode assumes dependencies under mathlib's `.lake/packages/`. Use `--packages DIRECTORY` for a sibling layout. This second arrangement was used for the report.

The driver creates a search path from the external libraries. It forces the build of the submitted project into a new `fresh/` under the extracted Lean project. All 30 submitted modules build in dependency order. The new kernel replay must agree with the archived log. The driver then builds the review files in separate directories. No THG library is on the search path for the five independent statement modules, EdgeWitness or AuditGeometry. Use a new work folder for a completely fresh rerun. The driver also accepts the individual stages `submission`, `review` and `smoothness` for incremental work. The review stage includes smoothness, so do not run both into the same directory.

### The statement, limits and regularity without the submitted proof

[The isolated driver](tests/statement_only.py) compiles the first five statement modules, [AuditScope](lean/AuditScope.lean), [AuditOmission](lean/AuditOmission.lean) and [AuditSingle](lean/AuditSingle.lean) with only pinned external dependencies on the search path. It copies each reviewed source to a new directory before compilation, so the submitted proof is unnecessary. In `AuditScope` the formalization of the rate limit on the regular set allows all four real parameters to vary at once. At a singular point it also proves that moving the lower curvature a distance `t` of the way toward `L/4` gives genuine regular instances for all sufficiently small positive `t`. The last three results in that file check a separate analytic obstruction to differentiability, conditional on the firm inequality or the normalized pair inequality and the indicated contacts. They do not assume the answer to the conjecture. The six results in `AuditOmission` include the general geometric margin and an explicit violating trajectory **for the relaxation**, conditional on the positive balance equation. The raw slack in that file equals `1 − μ/L` times the normalized directed slack in the companion note. The open interval, perturbation to strict data and dual necessity are analytic results. The four results in `AuditSingle` check the fixed-step interval example, including all distinct directed pairs and the unsquared norm.

To perform the independent build, use a fresh directory and a compiled mathlib at the revision above. Pass `--packages` for a sibling layout. For only the Lean build, omit the last two options. The optional checker and exporter are described in the following section.

```text
python -I -S tests/statement_only.py isolated --mathlib ABSOLUTE_MATHLIB_ROOT --exporter work/lean4export/.lake/build/bin/lean4export --checker work/checker/bin/nanoda_bin
```

The [standalone check](results/standalone.txt) and [printed types](results/standalone-types.txt) cover 31 named results. The five main propositions are defined in isolation. They are proved in the primary check. This standalone run shares earlier lemmas with the main export and adds 16 more. Do not add the two declaration counts. The optional offline snapshot below covers the main export. To check the extra 16 results repeat the isolated build.

### Independent type checker and negative control

Use the [lean4export tag v4.24.0](https://github.com/leanprover/lean4export/tree/v4.24.0) at `f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd` and [Nanoda 0.4.33](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25). For example, with Git, Lake and Cargo available, from this directory run

```text
git clone --depth 1 --branch v4.24.0 https://github.com/leanprover/lean4export.git work/lean4export
cd work/lean4export
lake build lean4export
cd ../..
cargo install --git https://github.com/ammkrn/nanoda_lib --rev 7aa17cf6d5aca6a298db935f5a317076db2d1e25 --locked --root work/checker --jobs 2 --bin nanoda_bin
python -S tests/lean_suite.py work --stage external --exporter work/lean4export/.lake/build/bin/lean4export --checker work/checker/bin/nanoda_bin
```

Append `.exe` to both binary paths on Windows. A single `--stage all` with the same binary arguments can replace the Lean and external stages on a clean workspace. The exports use format 3.1.0. Allow at least 1 GB in addition to your Lean, mathlib and Rust builds for temporary exports and the negative control.

The driver calls [cross_kernel.py](tests/cross_kernel.py). It exports the goal definitions alone, then exports the goals, proofs and transitive dependencies. It demands an identical initial byte stream, exact constant references for the five closed goals, value bodies for all named theorems and only `propext`, `Classical.choice`, `Quot.sound` as axioms. Nanoda checks the exported proof terms independently. In another copy the conclusion of `Referee.original_checked` replaces the proof term. The checker must reject it on type equality. The underscores in the pretty-printed [types](results/types-final.txt) are deliberate proof suppression in the display. The proof terms are present in the export.

### Inspect the compiled target

The [expanded definitions and theorem types](results/expanded.txt) were printed by the external checker from the full export. In the first part read `Referee.Source.Smooth`, `rhs`, `Claim` and `Tight`. Compare with `THG.textbook` at the end. This addresses a limitation of reading a proof whose type is displayed only as a short name. The definitions still use standard library primitives. Consult the [direct Lean statement](lean/AuditSource.lean) for the ordinary mathematical notation. To regenerate this printout after the external check, use

```text
python -I -S tests/print_targets.py work/export-final --checker work/checker/bin/nanoda_bin
```

### Optional local proof snapshot

For independent replay on this computer there is a separate `THG-referee-proof.ndjson.gz` file outside the audit ZIP. The file contains elaborated terms from the submission, review, Lean and library dependencies. It is a local verification aid, separate from the manuscript and its distribution. No binary is embedded. To recheck with the pinned Nanoda executable, choose a **new** work directory, allow at least 450 MB of free disk and run

```text
python -I -S tests/replay_export.py ../THG-referee-proof.ndjson.gz offline --checker work/checker/bin/nanoda_bin
python -I -S tests/print_targets.py offline --checker work/checker/bin/nanoda_bin
```

This route needs Python and Nanoda only. It tests the frozen terms and a corrupted copy without rebuilding from source. It compares the first 91,896,972 bytes with the digest of the separately generated statement stream. The files re-created here are derived from the same compressed bytes. For an independent export of the target and a test of source provenance, use the full Lean instructions above. See the [offline transcript](results/offline.txt).

| Stream | SHA-256 |
| --- | --- |
| Compressed snapshot | `11609478b1f73a78ae9c738b5a2bb7616f1d0a057861c03cd0e393e5b55d0270` |
| Independent statement | `1f8f1d5342075b07c2454b392c44cc2294b56fcf8179671617accb025ec688ba` |
| Joint export | `e963172859e28bbcf92fadc2be3af84bb50f75cb3b8e17b5bd3d0907a39922c6` |

### Proof dependencies

A [separate term traversal](tests/trace.py) follows types, values, projections and recursor rules from the declarations in the export. To run it after the offline replay or the full external check, use the corresponding directory.

```text
python -I -S tests/trace.py offline/joint.ndjson --out offline/trace.json
```

The [recorded traversal](results/trace.json) resolves every constant expression and projection type in 3,098,026 exported expressions. It finds no project definition in the type of `THG.textbook`. The theorem proof reaches 216 declarations with a `THG` name component, counting the root and grouping full inductive blocks. The types and bodies of the two goal definitions `Referee.Source.Claim` and `Referee.Source.Tight` reach zero submission declarations. Stopping at the first submission reference on each path from each of the two review proofs gives only `THG.textbook`.

The `all` metadata of noninductive declarations contains 980 names without separate declarations in this export. None occurs as a missing reference in a type or proof term. For example, `add_lt_add_left` has `mul_lt_mul_left'` as group metadata in the pinned [mathlib source with the to_additive attribute](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Algebra/Order/Monoid/Unbundled/Basic.lean#L123-L126). The tracer records these names separately. No absent term is silently accepted. The counts describe syntactic dependencies and include implicit arguments. Type checking is done by Lean and Nanoda.

### Transcripts and limits

- The [full clean rerun](results/complete-cycle.txt) rebuilt the 30 submitted modules and 19 primary review modules in one cycle and repeated the external check. The exported target, proof stream and Lean declaration log were byte-identical to the first complete check.
- [Submitted build](results/lean-submission.txt) and [actual declarations](results/lean-declarations.txt) record the source-based Lean build, the 25 named submitted results and the replay of 314 declarations on top of external libraries.
- [Review transcript](results/lean-final.txt) and [regularity test](results/lean-smoothness.txt) contain source hashes and axiom reports. The review also checks the exact history sum, stability retention, the stationary-point criterion, proximal existence and a conditional geometric argument. The report identifies which appendix arguments remain analytic.
- External checks with [38](results/kernel-38.txt), [52](results/kernel-52.txt), [62](results/kernel-62.txt) and [70](results/kernel-70.txt) named roots preceded the [complete check](results/kernel-73.txt). The latter includes the direct extended-valued formulation, supplementary one-step gap results and the three results in `AuditKink`. `AuditScope`, `AuditOmission` and `AuditSingle` are checked separately in the standalone run. To replay the smaller selections after a full build, see the option combinations in `tests/cross_kernel.py` and the search path in `tests/lean_suite.py`. The larger run contains the earlier results.
- The [gap supplement](lean/AuditGapSharp.lean) concerns the objective value at the second proximal evaluation, after one update. The [smoothness supplement](lean/AuditKink.lean) distinguishes the attained maximum from the supremum when a second derivative is required. These additions are separate from the proof of THG. No claim of priority is made for them.

## Report and editorial patch

The report and companion note use standard TeX packages. Tectonic 0.17.0 was used. To build both and verify the suggested patch against the extracted submission, use

```text
tectonic report/referee.tex
tectonic report/locality.tex
cd work/THG-Conjecture-3
git apply --check ../../report/clarifications.patch
cd ../..
```

The check does not apply the patch. A temporary copy was also typeset with the proposed edits, including a short domain argument in a new Appendix D. The optional patch changes only the three manuscript source files. It does not change the proof artifacts or the original version under review. A local report rebuild can change metadata and hashes. Run the package checks before rebuilding.

`python -S tests/consistency.py` checks the recorded source hashes, transcripts, result counts and local README links. `python -S tests/package.py --zip PATH_TO_AUDIT_ZIP` verifies both the manifest and ZIP entries. To package an edited copy, use `python -S tests/package.py --build NEW_NAME.zip`. The script includes the report, companion note, patch, code, exact results, clearly labelled numerical suggestions and text transcripts. It excludes caches, compiled Lean files, proof exports, the original submission and all third-party materials.
