# Lean 4 proof guide

[THG.lean](THG.lean) imports the project, prints the definitions and checks the public theorem statements and axiom dependencies. The scripts were tested with Lean 4.24.0 and mathlib [f897ebc](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7), pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). From this directory use

```text
lake exe cache get
lake build
lake env lean --run KernelReplay.lean
```

No Python data, imported certificates, solvers, optimization libraries or project axioms are needed. Elan and Lake may download Lean and Git dependencies on first use. The compiled external library cache is optional but saves substantial build time.

## The exact statement

Start with [THG.textbook](THG/Textbook.lean) for a theorem type containing **no project definitions**. It uses mathlib’s `Differentiable`, `StrongConvexOn`, the Lipschitz inequality on the actual `gradient` and the $n$-fold iterate of the gradient descent map. The lemma `firstOrder_iff_strong` differentiates a secant inequality in one direction and takes a weighted sum of two tangent inequalities in the other. The lemma `run_iterate` converts the recursion into ordinary function iteration.

The main entry points to the proof are [THG.conjecture_three](THG/Printed.lean) and [THG.sharp_space](THG/Lift.lean). Both state `IsGreatest` for the set of attainable final gradient norms in a specified nontrivial complete real inner product space. Thus existence and the upper bound have the same parameters and dimension. No limiting worst case, dimension-dependent rank restriction or fixed horizon is assumed.

[THG.SmoothSC](THG/Gradient.lean) uses `HasGradientAt f (g x) x` for every $x$, $\|g(x)-g(y)\|\le L\|x-y\|$, and the first-order strong convexity inequality $2(f(x)-f(y)-\langle g(y),x-y\rangle)\ge\mu\|x-y\|^2$. The minimizer assumption is $\forall y,\ f(s)\le f(y)$. The distance bound is $\|x-s\|\le R$. [THG.run](THG/Conjecture.lean) takes the **actual** step $h/L$ and returns the point after $n$ updates. The quantity optimized is $\|g(\operatorname{run}(h/L,g,x,n))\|$.

* `conjecture_three` uses the printed fraction $\kappa/(\kappa-1+((1-\kappa h)^{-1})^n)$ for $n>0$ where defined. It explicitly fills $\kappa=0$ and $1-\kappa h=0$.
* `sharp_space` uses the polynomial quotient and includes $n=0$. The definitions `curve`, `rate`, `prog` and `geo` can be inspected in [Conjecture](THG/Conjecture.lean) and [Balance](THG/Balance.lean).
* [THG.sharp_all_steps](THG/Growth.lean) uses `fullCurve` for $h\ge0$, continuing by $(h-1)^n$ past $2$. This avoids any ambiguous extrapolation of the printed fraction.
* `best_step` and `best_equal_curvature` prove the unique minimum of the factor for $n>0$. For the unnormalized quantity uniqueness requires $R>0$. At $R=0$ the attainable maximum is zero for every step.

## Public claims in the replay

All names are in namespace `THG`. [KernelReplay.lean](KernelReplay.lean) lists 25 claims. They use actual real arithmetic and quantify over all parameters in their hypotheses.

| Claims | What is checked |
|---|---|
| `gradient_upper`, `gradient_attained`, `sharp_line` | Upper bound and explicit existence on the line, with the maximum also stated as `IsGreatest`. |
| `textbook` | Exact maximum for $n>0$ written entirely with standard mathlib definitions. |
| `gradient_attained_space`, `sharp_space`, `conjecture_three` | Attainment in each nonzero real Hilbert space and the two formulations of the exact maximum for $0\le h\le2$. |
| `sharp_all_steps`, `optimum`, `best_step`, `best_equal_curvature` | Larger steps, the balanced minimizer, and uniqueness for the actual extended curve, including $\kappa=1$. |
| `gradient_rigidity` | For $n,R>0$, $0<h<2$, $0\le\mu<L$, equality forces full radius, $L(x_n-s)=g(x_n)$ and an orthogonal two-mode gradient representation. One mode is zero on each strict branch. This statement uses the unscaled gradients. |
| `orthogonal_example`, `balanced_example` | Lift an extremizer to a line plus an orthogonal quadratic. The second theorem specifies the mixed objective, all iterate positions and terminal norm for any such split at balance. |
| `near_modes` | If every directed interpolation slack is small in a unit-step history, the gradients are close to orthogonal geometric modes, with an explicit dimension-free estimate. This is the key quantitative step at balance in Appendix A. |
| `terminal_region`, `realize_region` | Necessity and sufficiency of the attainable pair formula of Section 6 in units $L=1$. The upper theorem assumes $n,h>0$, $p>0$ and the first branch active, including equality. The reverse construction is on the real line. |
| `prox_upper`, `prox_attained` | Upper bound for the relaxed proximal residual and attainment on the real line for all $0\le h\le2$. |
| `prox_region`, `prox_realize_region` | Both directions of the progress-side feasible region in proximal variables. |
| `Region.gap`, `Region.gap_possible`, `prox_gap_bound`, `prox_gap_attained` | Optimization of the scalar region and the corresponding upper and matching lower results for the terminal proximal gap. |

For the proximal statements [StrongOn and Prox](THG/Moreau.lean) use a set $C$ as the effective domain, a real-valued map on it, a selected global minimizer, and a map $P$ that actually minimizes the proximal objective at every input. The function represents $\lambda\psi$, the curvature parameter is $\beta=\lambda\delta$, and the gap is scaled by $\lambda$. No existence theorem for minimizers of general extended-real functions is assumed implicitly. Ordinary proper closed convex objectives in finite dimensions with a minimizer supply these data. Attaining examples include a singleton domain.

## Proof map

1. [Gradient](THG/Gradient.lean) proves both conversions between the smooth class and the lower and upper first-order models. [Local](THG/Local.lean) derives directed interpolation and contractions from these models. Necessity suffices for the upper bound.
2. [Scalar](THG/Scalar.lean) and [Weights](THG/Weights.lean) establish the prefix inequalities, sign properties, products and recurrences for balanced weights. [Cuts](THG/Cuts.lean) and [History](THG/History.lean) establish the cut identities and the history inequality by induction. The end term vanishes by balance. The text sums the same cut relation by parts.
3. [Balance](THG/Balance.lean) uses real continuity and the intermediate value theorem to select a balanced pair. [Transfer](THG/Transfer.lean), [Upper](THG/Upper.lean) and [Conjecture](THG/Conjecture.lean) prove the two transfers and the upper bound including the degeneracies. [Switch](THG/Switch.lean) identifies the unique minimizer of the two-branch formula.
4. [Huber](THG/Huber.lean) and [Examples](THG/Examples.lean) prove the one-dimensional lower bounds and the explicit trajectory. [Lift](THG/Lift.lean) supplies orthogonal extensions. [Printed](THG/Printed.lean) checks the fraction itself. [Textbook](THG/Textbook.lean) proves the mathlib formulation. [Growth](THG/Growth.lean) treats the larger-step range.
5. [Saturation](THG/Saturation.lean), [Tight](THG/Tight.lean), [Modes](THG/Modes.lean), [Rigid](THG/Rigid.lean) and [Sharp](THG/Sharp.lean) give the equality implications.
6. [Joint](THG/Joint.lean), [Pair](THG/Pair.lean) and [Region](THG/Region.lean) prove the progress-side joint estimate and comparison theorem. [Moreau](THG/Moreau.lean), [Prox](THG/Prox.lean) and [ProxRegion](THG/ProxRegion.lean) transfer the conclusions to actual proximal maps and exhibit attainments.

### Scaling of the stability lemma

In [Stability](THG/Stability.lean), `THG.near_modes` assumes $0<p,r\le1$ and $n>0$. The input bound on the directed slacks is $0\le (p+r)Q_{ij}^{p,r}\le\varepsilon^2$, with $Q$ in unit-step coordinates. For each $i\le n$ the theorem checks
$$
  \|g_i-p^i u-(-r)^i v\|\le (2i+1/(p+r))\varepsilon
$$
for a single orthogonal pair $u,v$. At the switch use $\varepsilon=h\sqrt{(1-\kappa)\Delta/\omega}$ in the notation of Appendix A. Dividing by $h$ gives the estimate used there for $e_i$. The deficit-to-slack inequality, the construction and rescaling of the nearby maximizer and the sharp asymptotic orders in Theorem 9 are analytic arguments in the note. The Lean statement isolates the small-slack implication.

## What the checks mean

[The build transcript](../results/lean-build.txt) records the printed interfaces. [The second pass](../results/kernel-replay.txt) reads project object files, collects the transitive closure of the listed theorems, and starts from an environment containing the external modules only. It replays those declarations using `Lean.Environment.replay` and collects axiom dependencies. It rejects project axioms, unsafe or partial declarations in this closure, and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The replay uses the same Lean kernel as the build. It provides a second check of proof terms and does not replace trust in Lean or the external libraries.

The project does **not** formalize the full interpolation sufficiency theorem, the semidefinite solver, the rational-density proposition, every secondary statement about monotonicity in $n,\kappa$, the typographical observation, or the literature search. The sharp norm proof requires none of them. The table describes the scope of the checked equality and joint statements. The manuscript also describes the sampled function values and the two-branch joint bound analytically. Exact finite primal and dual replays are separate Python checks. Appendix B is proved analytically. Its nonconstant example also has an independent [rational checker](../src/primitive_check.py). The extension formulas and the one-point interpolation result in Appendix C are also analytic, with [finite tests](../src/extension_check.py) in exact arithmetic.
