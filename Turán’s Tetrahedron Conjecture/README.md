# Turán’s tetrahedron conjecture

## Result of 16 December 2026

The ordinary density is bounded by

    5/9 ≤ π(K₄⁽³⁾) ≤ 686282206202669043063694223482811147379
                      / 1231435606249638957500000000000000000000
                    < 0.557302552175469.

The upper bound is a computer-assisted research result. It improves the cited December fraction by about 0.000002296787. The remaining gap is about 0.001746997. **The unrestricted conjecture remains open.** No external review or priority claim is implied.

For any fixed multiset template on at most six colours whose blow-ups are tetrahedron-free, the exact maximum over all such templates and all real weights is 5/9. Section 5 of the [research note](output/pdf/note.pdf) also classifies equality, after discarding zero weights. There are cyclic refinements and one further six-colour family up to relabelling.

The [LaTeX source](note.tex) is split into sections. Compile from this directory with `tectonic --outdir output/pdf note.tex` or a standard LaTeX installation with the packages in the preamble. The [outreach draft](email-to-correia.md) is unsent. The independently runnable release is `tetrahedron-replay.zip`. It omits local compilers, regenerable caches, the email and most of the October checkout.

## Shortest replay

From the root, use CPython 3.12 with assertions enabled. The first two commands need only the standard library. The December wrapper reads the pinned source, checks its hash and uses the published census and Gram functions without the Linux memory monitor. Every coefficient, sign and comparison is computed with integers. No saved maximum, optimizer or matrix library is needed.

```sh
python -I -B baseline.py
python -I -B verify.py
node split/check.cjs
python -I -B split/classify.py
node split/tests.cjs
```

The last three commands verify the separate restricted theorem. Use Node.js 24.18 or a compatible release. See [the template guide](split/README.md). The classification uses the coverage and proof trace checked by the preceding Node command.

Expected outputs include the October coefficient `14993367693127837/26880000000000000`, a unique new maximizer, the exact fraction at the top of this page, and five surviving full-support six-colour records. See [the Python replay](final-replay.log), [template coverage](split/replay.log), [classification](split/classify.log) and [negative tests](split/regression.log). The maximizing mask differs between representatives in the two enumerations. A check of the same shifted data with all curvature terms dropped gives approximately 0.557303039718.

## Independent arithmetic

The [December guide](correia/README.md) pins the source archive, uncompressed records and host table. To compute everything anew using the independent degree-sorted census, run the following with a 64-bit Rust compiler and CPython 3.12. Windows PowerShell can use `.\audit.exe` for `./audit`.

```sh
cd correia
python -I -B decode.py
rustc --edition=2021 -O -C overflow-checks=yes audit.rs
./audit
rustc --edition=2021 -O -C overflow-checks=yes cuts.rs
python -I -B validate.py ../candidate.json
python -B peak.py
python -I -B spot.py 34355544064 34124858368
python -I -B slack.py
python -I -B upstream.py
cd ..
```

The final validator compares fractions by cross multiplication after checking every denominator. The independent census covers 1,295,600 isomorphism classes, accounting for 6,328,684,392 labelled graphs. The upstream checker also passed its own expansion digest, 88 full-permutation checks and an added multiset comparison across all classes. See [the comparison log](correia/upstream.log), [validation](correia/final-validation.log) and [direct maximizer check](correia/peak.log).

## Formal proof boundary

The [Lean guide](lean/README.md) gives Linux and PowerShell instructions. Use Lean 4.24.0 without Mathlib. In PowerShell run `./lean/replay.ps1`. The [replay log](lean/rechecked.log) includes the dependencies of `Tetrahedron.Table.bound_cuts`. This checks the general reduction for a full-support maximum, including arbitrary signed five-slot tests and six-root second variations. The concrete certificate data, class coverage and integer comparisons are external. Compactness and the passage to the asymptotic limit are mathematical arguments in the note. The split-template certificate uses its own checker.

## Full October comparison

The standalone baseline only needs the JSON included in the release. The workspace has the full detached checkout in `jeong/`. For the portable release, clone a separate directory `jeong-full` and copy the missing checkout files into the bundled `jeong/`, or extract the revision there with Git as follows. Skip this step in the prepared workspace.

```sh
git clone --no-checkout https://github.com/taeyool/tetrahedron-turan.git jeong-full
git -C jeong-full archive --format=tar -o ../october-source.tar 28b83b6f215cb886d2abdc89b33fdae3f17a7e3f
tar -xf october-source.tar -C jeong
```

After the December audit, with NumPy, SciPy, highspy and a C++17 compiler with signed 128-bit support, run

```sh
python october.py --cross-check-pricing
python october_slack.py
```

The Windows wrapper adapts compiler and file paths. Tested with the [LLVM-MinGW UCRT x86-64 20261215 release](https://github.com/mstorsjo/llvm-mingw/releases/tag/20261215) extracted under `.deps/`, CPython 3.12.14, NumPy 2.3.5, SciPy 1.16.3 and highspy 1.15.1. Linux can use `c++` on PATH. The authors' separate [Lean release record](https://github.com/taeyool/tetrahedron-turan/tree/28b83b6f215cb886d2abdc89b33fdae3f17a7e3f/certificate/verification) was inspected, not rebuilt. [October summary](october/recheck.summary.json) and [near-maximizing classes](october/near.tsv) are included. Bit order is lexicographic in the October certificate and colexicographic in the December work.

## Discovery only

After the independent Rust census use `python refine.py` to run numerical column generation. It imports routines from `search.py` and `correia/hessian.py`. The run used NumPy 2.3.5, SciPy 1.16.3 and one OpenBLAS thread. The [recorded search](discovery/refine2.log) reached trial 41 with 544 nonzero terms. Platform-dependent numerical decisions may change the result. The submitted integer data are fixed in [candidate.json](candidate.json) and are never overwritten by the search. To test a new trial, pass its path to `verify.py`. The optional `python search.py` runs a preliminary linear program without curvature terms. Use a clean directory for regenerating discovery data if the input host table changes.

## Sources and attribution

- Jeong et al., [October paper](https://arxiv.org/abs/2609.27495v2) and [source revision](https://github.com/taeyool/tetrahedron-turan/tree/28b83b6f215cb886d2abdc89b33fdae3f17a7e3f). The included JSON is unmodified. See `jeong/LICENSE` and `jeong/NOTICE` for Apache 2.0 terms.
- Lidický and Volec, [Table 2 and Sections 4.3–4.4](https://arxiv.org/html/2610.33850v1) and [supplement](https://lidicky.name/pub/lpsdp/). Their numerical result and the private communication cited in the table were not independently reverified here.
- Tomás Correia, [Zenodo record 25262954](https://doi.org/10.5281/zenodo.25262954), version 1.0, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original verifier, TeX paper and source archive are unchanged. The new data give integer changes to the signed table, three rational Gram rescalings and additional curvature tests. The Windows wrappers omit resource monitoring as described above.
- This AI-assisted research draft is intended for independent checking. No external submission or message was made.
