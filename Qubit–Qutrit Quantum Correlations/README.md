# Complementary quantum correlations on a qubit and a qutrit

[Manuscript](output/pdf/qubit-qutrit-cqc.pdf) · [LaTeX](manuscript/main.tex) · [Unsent note for Zhang and Qian](notes/to-zhang-qian.md)

The universal statement is unresolved in this work. The sign is
$G=I(A:B)-I(Z:Q)-I(X:R)$ in **nats**. A negative value would disprove it.
The basis matrices store basis vectors as columns. The index of $|i,j\rangle$
is $3i+j$ in the target dimension. We use the standard basis and the positive
Fourier matrix on each side. Section 1 proves that this covers arbitrary
local mutually unbiased pairs in dimensions two and three.

## What is proved

| Result | Where to check |
|---|---|
| Any mixture of two product density matrices, all weights, arbitrary local factors. The qubit comparison of conditional entropies works in any finite Bob dimension. | [Theorem 4.1 and Lemma 4.2](manuscript/line.tex), [curvature](manuscript/qubit.tex) |
| Every state classical in any qutrit basis. In both families the gap is strict for nonproducts with two biased qubit readouts. | [Classical labels](manuscript/labels.tex) |
| For the original orthogonal branches, $G\ge0.25663355 p(1-p)$ at every prior. The minimizing configurations and the first two asymptotic terms follow at small minority weights. | [Pure factors](manuscript/tworays.tex), [uniform bound](manuscript/uniform.tex), [endpoint analysis](manuscript/endpoint.tex) |
| Independent small sum of squares for the previously reported sharp $8/3$ bound, an exact one-sided discrimination tradeoff, and $G>0.1215$ nat for the original equal mixture. | [Discrimination](manuscript/tri.tex), [one-sided tests](manuscript/threshold.tex) |
| Characterization of equality on the fair-qubit set and stability at each nonproduct equality there. | [Equality](manuscript/equality.tex), [neighborhoods](manuscript/transverse.tex) |
| A test using only the four joint measurement tables. Collinear conditional bias pairs suffice, even for full-rank entangled states. | [Four-table criterion](manuscript/collinear.tex) |
| Product second variation on every support and explicit relative radius for two biased readouts. The qutrit covariance coefficient 2 is optimal. | [Covariance](manuscript/covariance.tex), [anchors](manuscript/anchors.tex) |
| Ordinary neighborhoods at every full-rank product and at many singular products. A product limit of a violating sequence must have Bob on one of nine rays. For two biases the remaining limiting ratio is an explicit optimization on two qubits. | [Rank changes](manuscript/edges.tex), [fourth order](manuscript/quartic.tex), [support](manuscript/support.tex) |
| At a negative global minimum, all joint cells are positive. The state has rank six or has rank four on a plane spanned by a standard and a Fourier ray of Bob. | [Necessary conditions](manuscript/minima.tex) |
| Entire exchange-symmetric plane class including entanglement, an extension with an arbitrary qubit on the remaining line, and full-rank states invariant under Fourier exchange. | [Plane proof](manuscript/plane.tex), [interval details](manuscript/planecheck.tex), [extensions](manuscript/exchange.tex) |
| Two equivalent global tests and examples distinguishing them from stronger claims. | [Trace exponential](manuscript/dual.tex), [Gibbs family](manuscript/gibbs.tex), [crossed estimates](manuscript/examples.tex) |

The two-product and classical-label proofs are analytic. The proof of
product curvature depends on the exact rational covariance identity. The
symmetric plane proof uses a rigorous interval cover. Each of these
computer-assisted steps has two verification paths. The separate
discrimination identity is printed in full and needs no numerical search
output. All numerical experiments have finite scope.

## Recheck the results

Run commands from this directory. Python 3.12.14 was used. For PowerShell on
Windows the following creates an isolated environment. On a POSIX shell
use the usual virtual environment activation and set the three thread counts
with `export`.

```powershell
python -m venv .venv
. .\.venv\Scripts\Activate.ps1
python -m pip install -r requirements.txt
$env:OPENBLAS_NUM_THREADS='1'
$env:MKL_NUM_THREADS='1'
$env:OMP_NUM_THREADS='1'
```

The scripts below use the archived files. The independent interval cover
and the state rechecks may take several minutes. `check_grid.py`,
`check_tri.py` and `check_plane.py` use only the standard library.

```text
python src/controls.py
python src/checks.py
python src/check_reflections.py
python src/check_tri.py --table
python src/check_uniform.py --independent --table
python src/check_threshold.py --arb --table
python src/four_tables.py
python src/endpoint.py
python src/check_covariance.py
python src/check_grid.py
python src/check_plane.py
python src/check_plane_arb.py
python src/quartic.py
python src/interval_gram.py --also-reconstructed
python src/independent.py
python src/replay.py --verify
python src/separable.py --verify
python src/audit_results.py
python -m pytest -q
```

* `inputs/covariance_sharp.json` contains the rational Gram blocks. The
  first verifier constructs the target symbolically in FLINT, compares all
  coefficients, and checks the real symmetric spectrum via its exact
  characteristic polynomial. The second evaluates an integer determining
  grid, checks a strictly diagonally dominant integer congruence and verifies
  the kernel. Both require the claimed coefficient to be exactly 2.
* `inputs/plane_covers.json` contains a pair of compressed binary trees,
  with all interval bounds recomputed. The first verifier uses integer
  rounding at 112 fractional bits. The second uses Arb, different
  expressions and a new adaptive subdivision without reading the trees.
  The analytic small- and large-parameter arguments in the appendix are
  also necessary. `results/plane-integer.txt` and `results/plane-arb.txt` give
  the numbers of cells.
* `src/interval_gram.py` normalizes decimal Gram factors and encloses spectra
  and entropies with Acb and Arb, handling intervals that contain zero using
  positivity and the bound on $-u\log u$. `src/independent.py` uses explicit
  scalar Fourier sums and 90-digit mpmath on reconstructed factors.
  `src/replay.py --verify` uses every archived optimizer factor instead.
  Its default result is `tmp/confirmed.jsonl`. `src/separable.py --verify`
  builds exact products of terminating decimals, checking the 384 target
  rows in `results/separable.jsonl`. It writes `tmp/separable-intervals.jsonl`.
* `src/audit_results.py` recomputes the summary from the archived records.
  `results/statistics.txt` tabulates the raw versus checked values and the
  three screens in the paper. The raw optimizer loss can differ from $G$.
  Do not treat a negative objective or a rounded negative entropy difference
  as a violation.
* `src/checks.py` also verifies the examples and controls at 192 and 256 bits.
  `src/check_reflections.py` rechecks the full-rank example obstructing the
  reflection argument, whose exact vector is in the paper.
* `src/check_tri.py` compares the full polynomial over the Eisenstein integers.
  The proof uses no tolerance or external coefficient file.
* `src/check_uniform.py` interpolates 112 coefficients over the rationals.
  The independent option compares with an explicit symbolic expansion.
  `src/check_threshold.py` uses scaled integer square roots and a rational
  series enclosure. Its Arb check uses a distinct entropy formula and
  summation by parts. Both scripts work with just the standard library
  when the independent options are omitted.
* `src/endpoint.py` evaluates the one-angle comparison down to a prior of
  $10^{-1000}$. The proof of optimality near zero is asymptotic and has
  no numerical cutoff. The displayed finite values are feasible comparisons.
  `src/four_tables.py` computes the sufficient test on the four readout tables.

### Lean 4

From `formal/`, with elan installed, the pinned toolchain and Mathlib
revision are v4.24.0. A fresh checkout needs access to Mathlib and its
cache.

```text
lake update
lake exe cache get
lake env lean Curvature.lean
lake env lean Discrimination.lean
```

[Curvature.lean](formal/Curvature.lean) proves `CQC.scalar_log_bounds` for
the actual real logarithm and square root and the pointwise comparison
`CQC.collinear_margin`, in addition to other algebraic steps.
The kernel reports only the standard axioms in
[the log](results/lean-verification.txt).
[Discrimination.lean](formal/Discrimination.lean) checks the ten-coordinate
polynomial identity and the positivity of its blocks over the reals.
Its `native_decide` step additionally trusts the Lean compiler and
native evaluator, recorded in [its log](results/lean-discrimination.txt).
The reductions to these statements and the quantum information proofs
are mathematical text. No Lean proof of the universal
inequality is claimed.

### Rebuild the manuscript

The file `manuscript/main.tex` includes the other TeX sources and the
bibliography. In `manuscript/` run the following command three times, then
copy `main.pdf` to the desired output name.

```text
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error --disable-write18 main.tex
```

The local build used MiKTeX with `--output-directory=../tmp/pdfs` and
rendered the PDF with Poppler for inspection. On TeX Live use
`-no-shell-escape` in place of `--disable-write18`.

## Regenerate experiments

Use a separate copy of the project to preserve the original data.
The following commands regenerate the main searches and replace outputs
of the same names. The checked files in `inputs/` allow verification
without rerunning any optimizer. A different BLAS, CPU or library build
can change an optimizer trajectory at the last bits.

```text
python src/search.py --starts 32 --steps 700 --workers 5
python src/retain.py
python src/factors.py --out inputs/factors.json
python src/replay.py --result results/confirmed.jsonl --workers 4
python src/search.py --n 5 --ranks 2 4 10 --modes biased both push --starts 16 --steps 750 --workers 3 --out results/control5.jsonl
python src/rays.py --starts 12 --workers 5
python src/separable.py --starts 24 --workers 5 --steps 650
python src/line_tests.py --count 600 --nodes 90
python src/refine_line.py
python src/anchors.py --starts 48 --workers 3
python src/transverse_tests.py --count 1500 --powers 160 --workers 4
python src/gibbs.py --starts 140 --workers 4 --steps 550
python src/rare.py --starts 180 --workers 5
python src/plane_rotations.py --starts 36 --workers 5
python src/reflections.py --starts 32 --workers 3
python src/rare_hessian.py --starts 12 --workers 4
```

The Gram search uses a complex $2n\times k$ matrix normalized after forming
$WW^\dagger$. For each start it minimizes
$w I(A:B)-I_Q-I_R$ plus the following three penalties.

* $12(t-I(A:B))_+^2$.
* $2\sum_{v=x,z}(b-|v|)_+^2$.
* $40(s-\min(I_Q,I_R))_+^2$.

| Mode | $w$ | $t$ | $b$ | $s$ |
|---|---:|---:|---:|---:|
| free | 1 | 0 | 0 | 0 |
| biased | 1 | .08 | .18 | .008 |
| strong | 1 | .30 | .32 | .04 |
| weak | 1 | .005 | .08 | .0006 |
| both | 1 | 0 | .06 | .002 |
| push | .985 | 0 | .09 | .004 |

For mode $i$ and start $j$ numbered from zero the seed is
$260814806+10^6n+10^4k+500i+j$. Results store the mode, rank cap, seed,
raw gap, two measured informations, two signed biases, spectrum and matrix.
The 960 terminal points include all 117 where the solver did not report
success. The 195 binary64 negative gaps were all positive for the
precise saved decimal factors. The replay found zero deviation from the
stored binary64 density matrices on this machine.

The ray search enumerates four choices of fixed or variable Alice rays
and orthogonal or arbitrary Bob rays for seven prescribed weights. Its
initializations, scaled loss and overlap penalties are in `src/rays.py`.
The separable search uses a different mode table in `src/separable.py`
and a product constraint on each column. Its first term count is three.
The line comparison uses quadrature for stress testing. Six low values in
dimension four on commuting data returned to machine precision as the
node count increased. The proof never relies on this quadrature.

Additional exploratory scripts test stronger assertions. In particular
a failed curvature or monotonicity test in these files is evidence
against that method alone.

```text
python src/dual.py
python src/cycle.py
python src/split.py
python src/sandwich.py
python src/skew_search.py
python src/sqrtcov.py
python src/flow.py
python src/spin.py
python src/fisher.py
python src/tilt_tests.py --starts 16 --workers 4
python src/tilt_tests.py --starts 24 --spin --workers 4
python src/parity.py
python src/xcurvature.py
python src/gibbs_plane.py
python src/gibbs_curvature.py
python src/odds.py
python src/odds_bounds.py
python src/rare_cross.py
python src/rare_hessian.py --starts 12 --workers 4
python src/cross_reflect.py --starts 36 --workers 3
python src/angles.py --starts 42 --workers 3
python src/dual_rate.py --starts 96 --workers 3
```

### Optional certificate discovery

Create `tmp/` first. The floating-point semidefinite search needs the
extra packages in `requirements-discovery.txt`. It is unnecessary for
checking the proof.

```text
python -m pip install -r requirements-discovery.txt
python src/sos_cov.py
python src/cov_opt.py
python src/rationalize.py --out tmp/recovered.json
python src/check_covariance.py tmp/recovered.json
python src/check_grid.py tmp/recovered.json
python src/check_plane.py tmp/new-plane.json --make
python src/check_plane.py tmp/new-plane.json
python src/triangular.py
python src/tri_sos.py
python src/tri_short.py
```

The covariance search uses a symmetry-reduced real Gram matrix, forces
the sharp null directions, then projects back to a rational affine
solution. The exploratory solver returned an inexact numerical status.
Only exact verification establishes the identity and positivity.
Regeneration can give a different valid Gram matrix. The three `tri`
experiments led to the small printed identity.

## Literature and controls

[Zhang and Qian v4](https://arxiv.org/html/2608.14806v4) is the baseline.
We matched their $3\times3$ example and a $2\times4$ coset violation.
The authors' named file `artifacts/cqc25-anchor-rational-gram.json`
was not found in the v2–v4 arXiv source archives or the public repositories
and archives searched. We did not reproduce that file. The
[independent 2 by 5 construction](manuscript/control.tex) has a
certified negative gap with or without small white noise. The
[Evidence Press candidate](https://www.evidencepress.org/releases/qutrit-complementary-discrimination/)
reports the sharp discrimination constant and equality cases. No
priority claim is made for either. See the [research log](notes/research.md),
[follow-up notes](notes/minima-and-exchange.md) and
[references](manuscript/refs.tex). Searches are bounded literature checks.
No one was contacted.
