# The exact worst-case final gradient norm

**Result.** This project proves Taylor–Hendrickx–Glineur's Conjecture 3 on its full parameter domain. The [research note](output/pdf/note.pdf) gives a human-readable proof. [Lean](lean/THG/Textbook.lean) checks the exact maximum for actual gradients over the real numbers, with arbitrary horizon and dimension. The computer experiments are separate from the proof.

For $x_{i+1}=x_i-(h/L)\nabla f(x_i)$ with $\|x_0-x_*\|\le R$, put $\kappa=\mu/L$ and $p=1-\kappa h$. The answer is

$$
\max\|\nabla f(x_N)\|=LR\max\left\{
\frac{p^N}{p^N+h\sum_{j=0}^{N-1}p^j},\ |1-h|^N\right\}.
$$

Here $N$ is any nonnegative integer, $0\le h\le2$, $0\le\mu\le L$, $L>0$ and $R\ge0$. Zeroth powers are one. The denominator is at least one. The smooth convex fraction is $1/(1+Nh)$. The proof works in each nonzero real Hilbert space.

[THG, §4.1.3](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=22) gave the curve and both extremizers. [Chikhi](https://arxiv.org/abs/2609.13765v2) proved the optimal convex step and [Jones](https://github.com/JD-Jones-ASES/thg-gradient-curve/tree/134788107eb28be0459555383a482a350bc953a4) subsequently proved the full convex curve. Existing gap estimates also imply the even-horizon result. The proof here covers the positive-curvature odd horizons as well. See the [literature audit](notes/literature.md) for precise claims, prior coverage and the distinction between Conjecture 3 and the separate step bracket printed below it. This is an AI-assisted research result without external peer review. The literature search cannot establish priority.

[Statement map and priority check](notes/statement-map.md) · [Lean 4.24.0 and pinned Mathlib revision](lean/README.md)

Allow a few seconds for `python -S src/replay.py` (33 pairs in 2.8 seconds locally on CPython 3.12.14). Budget tens of minutes for a first Lean build and replay, with extra time for downloads. This is a planning estimate.

## Where to start

* [Sections 2–4 of the note](output/pdf/note.pdf#page=4) give the interpolation certificate and the transfer between curvature bounds. Section 5 identifies all maximizing gradient trajectories for $R>0$, $0<h<2$, $\mu<L$ and $N>0$.
* [Section 6](output/pdf/note.pdf#page=8) gives the exact joint range of the final gap and gradient norm up to and including the switch. A scalar piecewise quadratic can reproduce both at once, with no increase in the initial distance. It also gives consequences for relaxed proximal minimization.
* [Section 7](output/pdf/note.pdf#page=10) proves existence of rational sharp duals at rational interior inputs. The [experiment guide](notes/experiments.md) documents the two SDP models, extraction, sample calculations, validation and failed strengthening.
* [Appendix A](output/pdf/note.pdf#page=12) quantifies stability. With normalized gradients $e_i=\nabla f(x_i)/L$ and deficit $\Delta=R^2-\|e_N\|^2/\Gamma_N^2$, a run is within $C\sqrt\Delta$ of an exact maximizer in both positions and normalized gradients. The exponent is sharp. The constant can diverge on approach to the switch even though it is finite at the switch.
* [Appendix B](output/pdf/note.pdf#page=14) characterizes the primitive constant schedules of [Zhang and Jiang](https://arxiv.org/pdf/2611.05242#page=5). The joint range also holds for primitive nonconstant schedules. The schedule $(52/45,53/32,52/45)$ at $\kappa=1/4$ gives exactly the region in Figure 2.
* [Appendix C](output/pdf/note.pdf#page=15) finds exactly where a maximizing run, together with a minimizer and its value, determines the objective. At a mixed equality trajectory this is a triangle joined to a rectangle. At distance $\delta$ from the set, the value interval has length $(L-\mu)\delta^2/2$ and the gradient set has diameter $(L-\mu)\delta$.
* [The Lean guide](lean/README.md) lists assumptions, statements and the distinction between Lean, the mathematical proof, and the finite arithmetic checks. [The draft to Salah Chikhi](UNSENT_EMAIL.md) is a local, unsent text. No contact was made.

## Evaluate a step or find the optimum

Use the [calculator](src/evaluate.py) with an iteration count, $\kappa$ and an optional normalized step $h$. No external packages are required. Inputs are rational numbers or decimal strings. The switch is bracketed by rational comparisons, then decimal endpoints are rounded outwards.

```text
python -S src/evaluate.py 3 1/4 3/2 --L 5 --R 2
python -S src/evaluate.py 2 0
```

For the first command the actual step is $3/10$, the exact worst-case norm is $5/4$, and $h_*\in[1.434793683894,1.434793683895]$. The minimum worst-case norm lies in $[0.8219581004517,0.8219581004518]$. The second command gives the convex two-step optimum $h_*=3/2$ with normalized norm $1/4$.

## Replay the exact calculations

After unzipping, use `python -S src/package.py --verify-files` inside the extracted directory to compare the delivered files with `SHA256SUMS`. This checks file integrity. The mathematical tests below do not depend on the manifest.

Run all commands from the project root unless a different working directory is shown. The recorded tests used CPython 3.12.14. No dependencies, network access or optimization solver are required for this block. Keep assertions enabled, so omit `-O`. The `-S` flag prevents loading site packages.

```text
python -S src/replay.py
python -I -S src/rational_check.py
python -S src/audit_replay.py
python -S src/stress.py
python -S src/comparison_tests.py
python -S src/stability_tests.py
python -S src/primitive_check.py
python -S src/extension_check.py
python -S src/grid.py
```

The first three commands check the 33 explicit algebraic or rational certificates, the 16 selected rational certificates, and the archived LP and SDP audits. The next three run exact regression tests and refresh `results/stress.json`, `results/comparison.json` and `results/stability.json`. The next two verify the nonconstant example in Appendix B and test the extension formulas in Appendix C. The latter refreshes `results/extensions.json`. The final command replays rational certificates for all 678 rows of the larger numerical grid. It uses big integers and takes longer. Repeated parameter triples across test sets are intentional.

For a quick test of both objectives at the three-step positive-curvature switch, run

```text
python -S src/replay.py results/certificates/switch_3_1_4.json
```

## Check the proof with Lean 4

With Elan, Git and a working network for the initial dependency download, use the pinned toolchain and Lake manifest.

```text
cd lean
lake exe cache get
lake build
lake env lean --run KernelReplay.lean
cd ..
```

The last command inside `lean` reloads and rechecks project declarations through **Lean's own kernel** over the external libraries, rejecting project axioms or unapproved dependencies. See [the build transcript](results/lean-build.txt) and [kernel replay](results/kernel-replay.txt). The mathematical proof can be checked without either Lean or an optimizer.

## Reproduce the search and regenerate data

These optional commands overwrite matching results. Use a separate copy to preserve the archived numerical runs. Install [requirements.txt](requirements.txt) in a fresh Python 3.12 environment, for example with `python -m venv .venv`, activate it, then run

```text
python -m pip install -r requirements.txt
python src/model_tests.py
python src/pep.py --mode small --model both --solver CLARABEL
python src/pep.py --mode small --model raw --solver CVXOPT
python src/pep.py --mode full --model scaled --solver CLARABEL
python src/solver_audit.py
python src/discover_primitive.py
python src/exact.py --extended
python -S src/rationalize.py
python -S src/grid.py --generate
```

Repeat the replay block after regeneration. Floating-point answers, statuses and the order of near-ties can depend on the platform. `solver_audit.py` selects the five largest apparent relative excesses from that run. `discover_primitive.py` compares a rounded reconstruction against the published rational witness. This optional search may depend on the numerical solver. `primitive_check.py` verifies the saved witness directly. `src/grid.py` expects the complete grid, including success on all 678 problems. The archived grid and all its rational certificates are already present.

### Files and trust boundaries

| Location | Contents |
|---|---|
| `src/evaluate.py`, `src/target.py` | Branches, exact switch bracketing and direct scalar objectives |
| `src/pep.py`, `src/model_tests.py` | CVXPY/Clarabel and CVXOPT search, exact coefficient comparisons on representable inputs |
| `results/numerical/` | Floating-point CSV summaries, small solution matrices, five reruns and their audit |
| `results/recovered.json` | Restricted-dual LP candidates and the corresponding exact reconstructions |
| `src/certificate.py`, `src/algebraic.py`, `src/exact.py`, `src/replay.py` | Construct and expand weighted interpolation and explicit squares, including algebraic switches |
| `results/certificates/` | Human-readable JSON, including primal scalar trajectories, polynomial data and dual squares |
| `src/rationalize.py`, `src/rational_check.py`, `src/grid.py` | Construct and independently check rational multipliers and exact PSD on a complement |
| `results/rational/`, `results/grid.jsonl.gz` | Selected individual rational certificates and the full compressed grid in CSV order |
| `src/discover_primitive.py`, `results/primitive.json`, `src/primitive_check.py` | Nonconstant schedule search, exact witness and independent checker |
| `src/extension_check.py`, `results/extensions.json` | Exact tests of extremal extensions, projection and additional-sample conditions |
| `lean/` | Lean 4 source, pinned manifest and a second kernel pass, independent of all experiment files |
| `manuscript/`, `output/pdf/note.pdf` | LaTeX, three vector figures and the compiled note |

## Rebuild the note and archive

All three figure inputs are included. The first two come from a script. Figure 3 uses exact coordinates directly in TikZ. To regenerate the first two and compile the note with Tectonic, use

```text
python -S src/figure.py
tectonic --outdir output/pdf manuscript/note.tex
```

The TeX engine may download fonts or packages on first use. The archive script uses only the Python standard library and an explicit file list. It includes the PDF and its sources, the code, the pinned Lean project, the experimental records and certificates, and a SHA-256 manifest. It excludes temporary work, toolchains, external libraries and copies of other authors' papers.

```text
python -S src/package.py
python -S src/package.py --verify
```
