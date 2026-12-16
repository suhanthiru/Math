# Target and literature audit

Reviewed 15 December 2026. The comparison below refers to the linked versions. This is a record of the search and its mathematical implications, with no claim of worldwide priority.

## Original problem

The [Optimization Online manuscript](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=22) by Taylor, Hendrickx and Glineur (THG), §4.1.3, equation (11) and Conjecture 3, is the specification. The journal reference is [Mathematical Programming 161 (2017), 307–345](https://doi.org/10.1007/s10107-016-1009-3). I checked the typeset display on p. 22 and the earlier definitions of the two test functions against the algebra below. Some extracted text loses the negative exponent and the norm subscript.

* The iteration is \(x_{i+1}=x_i-(h/L)\nabla f(x_i)\) for \(0\le i<N\), with the **dimensionless** step \(0\le h\le2\). The measure is the Euclidean **norm** at \(x_N\), given \(\|x_0-x_*\|\le R\). There is no averaging and no initial function-gap assumption. The SDP maximizes the square of this norm.
* [THG Definition 1](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=5) uses \(0\le\mu<L\), with finite \(L>0\) for this gradient method. Here \(R\ge0\) and \(\kappa=\mu/L\). We also include the elementary case \(\mu=L\) set aside by THG, and allow zero iterations. Thus the usual condition number is \(1/\kappa\) when \(\mu>0\). Smoothness and strong convexity are inequalities. A function with curvature exactly \(L\) is admissible for every prescribed \(\mu\le L\). The convex limit is expressly discussed on p. 22.
* For \(p=1-\kappa h\ne0,\ \kappa>0\), the first entry of THG's maximum is
  \[
     P_N=\frac{\kappa}{(\kappa-1)+p^{-N}}
        =\frac{p^N}{p^N+h\sum_{j=0}^{N-1}p^j}.
  \]
  This follows by multiplying through by \(p^N\) and using \(1-p^N=\kappa h\sum_{j<N}p^j\). The second entry is \(C_N=|1-h|^N\). The answer is \(LR\max(P_N,C_N)\). The gradient norm and the breakpoint both involve exponent \(N\). The function-gap problem in §4.1.2 involves \(2N\).
* Write \(G=\sum_{j<N}p^j\). The denominator \(1+h(1-\kappa)G\ge1\) is positive throughout the closed domain, since \(G\ge0\) for \(-1\le p\le1\). At \(\kappa=0\), \(P_N=1/(1+Nh)\). For \(N>0,p=0\) it is zero. For \(p<0\) the printed first term is signed and can be negative. In that regime \(|P_N|\le |p|^N\le C_N\). A negative radius is never used.
* With empty sum zero and zeroth powers one, \(N=0\) or \(h=0\) gives factor one. At \(h=2\) it is also one. With \(R=0\) the trajectory is stationary. At \(\mu=L\) the class reduces to translated quadratics plus a constant and the factor is \(C_N\). At \(h=1\), \(\mu=L\), \(N\ge1\) the factor vanishes.
* For \(p>0\), set \(a_j=1+h\sum_{\ell=1}^j p^{-\ell}\). The THG example with \(\tau=R/a_N\) is \(f_{1,\tau}(x)=Lx^2/2-(L-\mu)(|x|-\tau)_+^2/2\). From \(R\), \(x_i=\tau a_{N-i}\), \(g_i=L\tau p^{i-N}\) in physical units. The other example is \(f_2(x)=Lx^2/2\), \(x_i=(1-h)^iR\). Both use \(x_*=0\). Sections 1 and 5 of the note address which examples attain the maximum and how they may mix.
* For \(N\ge1,\ \kappa<1\) there is a unique positive switch \(1<h_*<H=2/(1+\kappa)\), given by \((h_*-1)^Na_N=1\). This minimizes the factor even among all positive steps, as any \(h\ge2\) allows the quadratic factor at least one. At \(\kappa=1\) the minimizer is 1. Uniqueness for the unnormalized worst case presumes \(R>0\) and \(N\ge1\).

### Matching the smooth function class

THG allow a proper closed convex extended-real function in their general subgradient definition. The lower-curvature condition is convexity of \(f-\mu\|\cdot\|^2/2\). At finite \(L\) their Lipschitz inequality on all subgradient pairs, together with a minimizer \(s\), yields the ordinary differentiable class in the note. Here is a direct check in \(\mathbb R^d\).

For arbitrary \(x\) and \(\eta>0\), minimize \(f(y)+\|y-x\|^2/(2\eta)\) over \(y\). A minimizer exists by lower semicontinuity and coercivity since \(f\ge f(s)\). Let \(v=(x-y)/\eta\in\partial f(y)\). The subgradient inequality gives \(\langle v,y-s\rangle\ge f(y)-f(s)\ge0\), so \(\|y-s\|\le\|x-s\|\) by expanding \(\|x-s\|^2\). Comparison with \(0\in\partial f(s)\) gives \(\|v\|\le L\|x-s\|\). Thus \(y\to x\) as \(\eta\downarrow0\) and \(f(y)\le f(s)+L\|x-s\|^2\). Lower semicontinuity gives \(f(x)<\infty\) for every \(x\).

A finite convex function on the full space has a subgradient everywhere, unique here by the Lipschitz condition. Writing that selection as \(g\), the two subgradient inequalities bound \(f(x+d)-f(x)-\langle g(x),d\rangle\) between \(0\) and \(L\|d\|^2\), so \(g=\nabla f\). The reverse implication is immediate. The [mathlib theorem](../lean/THG/Textbook.lean) starts from the differentiable formulation, using the usual strong convexity inequality along segments. The extended-real reduction above is analytic.

### Separate typographical issue on the same page

The printed lower estimate for the **optimal step**, below the conjecture in the linked author manuscript, has an apparent missing \(1/\kappa\). By monotonicity a valid lower bound is \(1+P_N(H)^{1/N}\), where
\[
 \frac1{P_N(H)}
 =\frac{\kappa-1}{\kappa}
    +\frac1\kappa\left(\frac{1+\kappa}{1-\kappa}\right)^N.
\]
For \(\kappa=1/4,N=2\) the base of the printed expression is \(-3+25/9=-2/9\). With the factor it is \(73/9>0\). This concerns the auxiliary step bracket only. Conjecture 3 itself uses the formula above.

## Earlier results and the gap they leave

The search included arXiv full text and abstracts, Optimization Online, author publication lists, searches for related proximal residual criteria, GitHub and public proof trackers. Examples of query terms include “Conjecture 3” with “Taylor” and “gradient norm”, “last-gradient sharp descent”, “initial distance” with “strongly convex” and “constant stepsize”, “Chikhi” with “s-composability”, both September arXiv identifiers, “thg-gradient” and “relaxed proximal point” with “last-iterate residual”. The later search for a public proof repository was important. A search limited to arXiv would have missed Jones.

| Source | Scope and relevance |
|---|---|
| [THG, §4.1.3 and Theorems 4–5](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf) | Proposed the curve and examples. The finite smooth strongly convex interpolation theorem makes the unrestricted-rank Gram PEP exact when dimension is unrestricted. The bound proved here holds for each fixed positive dimension. |
| [Wang, Ma, Yang and Zhou, §3](https://arxiv.org/pdf/2410.08890) | Theorem 3.1 and Remark 3.1 give the relaxed proximal bounds through \(\sqrt 2\). In the convex case a unit-smooth function can be represented as a unit Moreau envelope. The gradient is the proximal residual, including at the final evaluation. |
| [Grimmer, Shu and Wang, Example 2](https://arxiv.org/pdf/2410.16249v2) | The constant schedule compatible with their composability identities is determined by the convex balance equation. |
| [Jinze Zhao](https://arxiv.org/abs/2609.11784) and [Salah Chikhi, v2](https://arxiv.org/abs/2609.13765v2) | Zhao (10 September 2026) and Chikhi (12 September, revised 20 September) prove constant-step \(s\)-composability at balance. [Chikhi, Theorems 2–3 and §4](https://arxiv.org/pdf/2609.13765v2#page=7) give the exact optimal convex step and value for every positive horizon, using the potential at the switch and matching obstructions elsewhere. The text following Theorem 3 explicitly leaves the full convex curve open there. |
| [JD Jones, proof and Lean project, revision 1347881](https://github.com/JD-Jones-ASES/thg-gradient-curve/tree/134788107eb28be0459555383a482a350bc953a4) | The [README](https://github.com/JD-Jones-ASES/thg-gradient-curve/blob/134788107eb28be0459555383a482a350bc953a4/README.md) and [proof](https://github.com/JD-Jones-ASES/thg-gradient-curve/blob/134788107eb28be0459555383a482a350bc953a4/Proof.md) resolve the entire \(\kappa=0\) case, including all nonnegative steps, equality trajectories, a joint estimate, proximal residuals and a progress-side proximal gap bound. The [written supplement, Part II, (E8)–(E13)](https://github.com/JD-Jones-ASES/thg-gradient-curve/blob/134788107eb28be0459555383a482a350bc953a4/Proof.md#quantitative-stability-of-the-two-strict-branches) proves square-root estimates on the strict branches and observes loss of uniformity. It also describes agreement along the corresponding segments. The repository excludes positive strong convexity. Located through [AI Proof Watch](https://aiproofwatch.com/problems/last-gradient-sharp-descent) and checked against the primary source. The current project does not import Jones's files. |
| [Kim, Theorems 1.3 and 1.5](https://arxiv.org/pdf/2412.04427v2#page=3) and [Rotaru, Glineur and Patrinos, Theorems 2.2–2.3](https://arxiv.org/pdf/2406.17506v2#page=8) | The initial-distance-to-gap and initial-gap-to-gradient inequalities compose at an integer midpoint. This settles all **even** horizons and parts of the oscillatory side for odd horizons by the deduction below. Kim's Proposition 2.1 also uses curvature relaxation. |
| [Zhang and Jiang, Definitions 1–2, (3.1) and Theorems 3.3 and 3.6](https://arxiv.org/pdf/2611.05242#page=5) | Theorem 3.3 uses an initial gap. The primitive inequality (3.1) retains additional information about initial distance. Appendix B of the note shows that its slack for a constant step is exactly \(\mathcal H_N/h\) and characterizes the constant schedules that satisfy it. Theorem 3.6 gives the concatenation used for the nonconstant example. |
| [Luner and Grimmer, §5.1](https://arxiv.org/pdf/2402.12493#page=23) and [THG on proximal gradient](https://optimization-online.org/wp-content/uploads/2017/10/6282.pdf) | Related performance questions involving extrapolated points or one-step contractions between like criteria. Care is needed with both the initial and final measures. |

### What the midpoint argument proves

For \(N=2j\), Kim's gap estimate gives \(2(f_j-f_*)/L\le\Gamma_{2j}R^2\). The gradient estimate of Rotaru, Glineur and Patrinos, applied from the midpoint, gives \(\|\nabla f_{2j}\|^2/L^2\le\Gamma_{2j}\,2(f_j-f_*)/L\). This proves exactly the desired bound. The midpoint observation is a deduction from those statements.

For \(N=2j+1\) the corresponding upper factor is \(\sqrt{\Gamma_{2j}\Gamma_{2j+2}}\). It is sharp wherever both factors are oscillatory. For example, for \(\kappa<1\) this includes steps at least the switch for \(2j+2\). Distance contraction alone works from \(2/(1+\kappa)\) onward. For \(0<h\le1\) and \(\kappa<1\), strict loss in the midpoint estimate can be seen from
\[
 a_N^2-a_{N-1}a_{N+1}
   =h^2(1-\kappa)p^{-N-1}>0 .
\]
Thus equality of the two individual bounds would be the wrong criterion for a proof on that side.

### Extremal interpolants

For general smooth convex data, [THG, Remark 2](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=10) constructs an interpolant from quadratic upper models. [Azagra, Le Gruyer and Mudarra, Theorem 2.4](https://arxiv.org/pdf/1706.02235v4#page=7) give a largest convex extension in Hilbert spaces. For the unit-smooth convex class, the transformation \(g\mapsto \|\cdot\|^2/2-g\) preserves the class and exchanges the two orders. The existence of extremal interpolants is therefore prior work.

Appendix C derives their concrete forms for attaining data by direct interpolation. It shows that the difference is exactly half the squared distance to a segment or a polygon in normalized coordinates. The same pair attains the largest gradient separation at every point. Appendix A extends strict-branch stability to positive curvature, includes the mixed case at the switch, and gives the sharp exponent and the asymptotic order of the best constant near the switch.

### What this project establishes

The note and Lean development prove the full target including the positive-curvature odd horizons that are not supplied by these prior estimates. In particular the approach uses one geometric history inequality at balance, then varies either curvature parameter on the same data. The relaxation to a negative lower curvature is entirely auxiliary. The comparison theorem for arbitrary terminal gap and gradient pairs up to the switch, the positive-curvature equality structure and the rational-dual argument go beyond the single norm identity. The search did not locate a prior full positive-curvature proof. This statement is limited by indexing and the versions checked.
