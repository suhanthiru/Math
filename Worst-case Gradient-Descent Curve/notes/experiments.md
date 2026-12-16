# Experiments and certificate formats

The proof in the [note](../output/pdf/note.pdf) and the [Lean development](../lean/README.md) do not assume the correctness of any floating-point output. This file explains how the numerical search, the finite duals and the mathematical proof fit together. Commands are in the [root README](../README.md).

## 1. From the printed formula to small exact tests

[THG §4.1.3](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=22) uses the final **norm**. [The target audit](literature.md) gives the derivation of the regularized fraction before optimization. Set $L=R=1$ in the experiments. Write $e_i=\nabla f(x_i)$ for the unscaled gradient, $p=1-\kappa h$, $r=h-1$, $P=P_N$, $C=|1-h|^N$, and $\Gamma=\max(P,C)$. The letters `slow` and `fast` in the JSON refer to the first and second active terms, respectively. They do not compare the final sizes of the two terms.

These are exact values from direct iteration of the two scalar objectives. The last column is the **squared** optimal value of the Gram problem.

| $N$ | $\kappa$ | $h$ | Huber norm $P$ | Quadratic norm $C$ | $\Gamma^2$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 1/4 | 6/5 | 7/19 | 1/5 | 49/361 |
| 1 | 1/4 | 4/3 | 1/3 | 1/3 | 1/9 |
| 1 | 1/4 | 3/2 | 5/17 | 1/2 | 1/4 |
| 2 | 0 | 3/2 | 1/4 | 1/4 | 1/16 |
| 2 | 3/8 | 4/3 | 1/9 | 1/9 | 1/81 |
| 3 | 1/4 | 6/5 | 343/2971 | 1/125 | 117649/8826841 |
| 3 | 1/4 | 3/2 | 125/1673 | 1/8 | 1/64 |
| 3 | 1/4 | 8/5 | 27/419 | 27/125 | 729/15625 |

For instance, for $N=1$, $\kappa=1/4$, $h=4/3$ the Huber breakpoint is $1/3$. At $x_0=1$ its derivative is $1/2$. The next iterate is $1/3$, where the derivative is $1/3$. The quadratic steps to $-1/3$. Both have radius one. The matching dual is displayed below.

`src/target.py` evaluates values and gradients from the explicit objectives. It steps the iterates forward independently of the formula for the trajectory, compares the terminal derivative with the conjectured branch, checks the entire history and tests every ordered interpolation inequality. The Gram factor is $(1,e_0,\ldots,e_N)$ in dimension one. Its outer product is PSD by construction. For $p\le0$ the quadratic suffices. At $\kappa=1$ we use the identical-curvature condition directly.

## 2. The two SDP formulations

Put $x_*=e_*=0$ and $f_*=0$. The variables of the raw problem are $N+1$ function values and the $(N+2)$-by-$(N+2)$ PSD Gram matrix of $(x_0,e_0,\ldots,e_N)$. Set $x_i=x_0-h\sum_{j<i}e_j$ and $\|x_0\|^2\le1$. For each $i\ne j$ in $\{0,\ldots,N,*\}$ impose, with $d=x_i-x_j$ and $u=e_i-e_j$,

$$
Q^{\rm raw}_{ij}
=2(f_i-f_j-\langle e_j,d\rangle)-\|u\|^2
-\frac{\kappa}{1-\kappa}\|d-u\|^2
\ \ge 0 .
$$

These are twice the directed interpolation slacks of [THG, Theorem 4](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf). They are necessary and sufficient when $0\le\kappa<1$. Thus a feasible exact Gram matrix gives an interpolating objective in dimension at most $N+2$. In a prescribed smaller dimension an additional rank constraint would be needed for generic data. The matching scalar examples and the dimension-free upper proof resolve that issue for this optimum.

The raw PEP maximizes $\|e_N\|^2$. Extreme parameters can make this smaller than the absolute error of an otherwise accurate solve. In the second formulation define

$$
 y_i=\frac{x_i-e_i}{1-\kappa},\quad
 u_i=x_i-y_i,\quad
 v_i=\frac{f_i-\|e_i\|^2/2}{1-\kappa}-\frac{\kappa}{2}\|y_i\|^2.
$$

Then $e_i=u_i+\kappa y_i$ and

$$
 Q^{\rm raw}_{ij}=2(1-\kappa)
 \bigl(v_i-v_j-\langle u_j,y_i-y_j\rangle\bigr).
$$

Let $c=\max(|p|,|r|)>0$ and index the minimizer by $N+1$. Use Gram generators $x_0,y_i/c^i$, scalar variables $v_i/c^{2i}$, divide each raw constraint by $(1-\kappa)c^{2\min(i,j)}$ and the objective by $c^{2N}$. The map between the generators is triangular with nonzero diagonal. In either model each inequality has the form $\operatorname{tr}(M_{ij}G)+D_{ij}v\ge0$. The scaled objective is multiplied back by $c^{2N}$ when recording `primal_sq` and `dual_sq`. The PEP has no constraint that presupposes the conjecture.

**Independent assembly check.** `src/model_tests.py` converts the actual arrays of `src/pep.py` back from their binary64 entries to exact rational matrices on 54 representable cases. It substitutes the change of basis including the quadratic part of $v_i$ and compares both arrays with a third formula,
$2(f_i-f_j-\langle e_j,d\rangle)-\kappa\|d\|^2-\|u-\kappa d\|^2/(1-\kappa)$.
Both models match on all 1,386 directed edges apiece, as do the radius and objective. This specific test is exact because of the chosen parameters. It does not assume that arbitrary rational inputs can be represented by a floating-point solver.

## 3. Numerical evidence and attempted violations

The small grid uses $N=1,2,3$, $\kappa=0,1/4$ and $h=6/5,3/2,8/5$. The large grid adds $N=1,2,3,4,5,7,9,12,15,20$ and $\kappa=0,10^{-6},1/12,1/3,2/3,9/10,999/1000$. It uses the center of a 60-bisection switch bracket and offsets $\pm1/3,\pm10^{-5}$ of the nearer distance to $1$ or $2/(1+\kappa)$. Other samples include $10^{-4}$, $1$, $2/(1+\kappa)$, $1.9999$ and $1/\kappa$ when $\kappa>1/2$.

The following numbers are rounded signed relative errors `primal_sq / target_sq - 1`. Status strings and residuals are stored in the [numerical directory](../results/numerical). Even an `optimal` status does not constitute a proof.

| File | Optimal | Optimal inaccurate | Smallest error | Largest error |
|---|---:|---:|---:|---:|
| [Small Clarabel, both](../results/numerical/small_CLARABEL_both.csv) | 29 | 7 | −5.27e−8 | +8.68e−10 |
| [Small CVXOPT, raw](../results/numerical/small_CVXOPT_raw.csv) | 18 | 0 | −7.82e−10 | +5.02e−13 |
| [Full Clarabel, scaled](../results/numerical/full_CLARABEL_scaled.csv) | 364 | 314 | −8.21e−5 | +1.024e−7 |

**Reconstruction attempt.** `src/solver_audit.py` reran the worst five apparent excesses and stored the full matrices. Interpret their entries as exact dyadic rationals, symmetrize, and evaluate at the original rational $h,\kappa$. The checker `src/audit_replay.py` independently returns to $x_i,e_i,f_i$ and recomputes the raw inequalities and PSD by a pivoted Schur test. Every rerun violates an ordered pair. Four have an indefinite Gram matrix. The [audit](../results/numerical/audit.json) stores the exact scaled slack, its sign being the same as that of the raw slack.

| Grid index | $N$ | Violated raw pair | PSD |
|---:|---:|---:|:---:|
| 672 | 20 | (18,17) | yes |
| 515 | 12 | (12,10) | no |
| 506 | 12 | (8,11) | no |
| 629 | 20 | (0,1) | no |
| 620 | 20 | (0,1) | no |

The largest apparent excess occurs at $\kappa=999/1000$ and $h=2305842989979104402541/2304690087709087105024$. Its minimum scaled slack is about $-5.53\cdot10^{-8}$, and its squared radius also exceeds one. Rejecting specific infeasible points leaves open the possibility of a nearby feasible violation until an upper certificate is supplied. Every row now has such a certificate.

## 4. From multipliers to a proof

### A small recovered dual

In the raw coordinates, for $N=1,\kappa=1/4,h=4/3$, put $*=2$. The identity is

$$
\frac19\|x_0\|^2-\|e_1\|^2
=\tfrac13 Q_{01}^{\rm raw}+\tfrac16 Q_{10}^{\rm raw}
 +\tfrac13 Q_{1*}^{\rm raw}+\tfrac16 Q_{*0}^{\rm raw}+\tfrac16 Q_{*1}^{\rm raw}
 +\tfrac13\|x_1-e_1\|^2.
$$

Both scalar primal examples saturate every term. In a general balanced problem these examples suggest setting the multipliers on $i\to *$ to zero for $i<N$, and looking for a single terminal square. This restricts the dual to a linear program. The coefficient equations were solved numerically and then reconstructed by exact linear algebra, without fixing the value. [The three records](../results/recovered.json) have full column ranks 7, 12 and 12. All three reconstructions coincide with the balanced analytic formula. The largest change in any coefficient was below $4.8\cdot10^{-15}$. The exact LP replay rescales to the convention in §5, checks the raw matrix independently and checks the coefficient of the terminal square.

### Why the proof has two transfers

At balance, the only remaining square is terminal. The interior weights link the earlier gradients through the first-order relations of Lemma 2 of the note. Apart from the fixed normalization, the forward and backward weights factor into successive differences, as in [Chikhi §4](https://arxiv.org/pdf/2609.13765v2). In the unit-step variables the initial-distance telescope supplies the geometric weights $p^{-i-1}$. This points to the history $\mathcal H_N$ of equation (2.5).

Simply keeping $\mathcal H_N(p,r)\ge0$ on the whole curve fails. At $N=2,\kappa=0,h=8/5$, the admissible quadratic $f(x)=x^2/2$ from $x_0=1$ has zero directed interpolation slacks but
$\mathcal H_N=-160768/78125$. This follows by direct substitution in the unit-step history with $F=hf$ and $g=h\nabla f$. The example rules out that strengthening. It attains the predicted oscillatory branch.

The productive relaxation holds $p$ fixed and increases $r$ on the progress branch. The difference of the two potentials is a positive sum of contraction slacks after matching the coefficient of the function values. On the oscillatory branch one instead holds $r$ fixed and increases $p$. The lower curvature $1-\widehat p$ can be negative, while the final two inequalities still use the true nonnegative lower bound. The proof of the full curve is independent of the numerical evidence.

## 5. How the finite proofs are checked

### Explicit squares, including irrational parameters

[The 33 JSON files](../results/certificates) cover the initial 18 inputs, eight additional cases and seven algebraic switches. Fourteen files need only rational numbers. Nineteen use a real algebraic root, which may be a curvature of an auxiliary problem even at a rational input. The seven special switches are at

$$
 (N,\kappa)=(1,0),(3,0),(3,1/4),(5,0),(5,1/3),(7,0),(9,0).
$$

The top-level fields `h`, `kappa` and `n` describe the original instance. `p_aux` and `H_aux` give the auxiliary $p$ and upper curvature at balance. Set $d=1/\Gamma$. In the unit-step coordinates of the note $g_i=h e_i$, $F_i=h f_i$, so $Q_{ij}=hQ^{\rm raw}_{ij}$. Each certificate specifies

$$
 h\|x_0\|^2-\frac{d^2}h\|g_N\|^2
 = \sum_{i\ne j}\lambda_{ij} Q_{ij}
 +\sum_\ell c_\ell\left\|\sum_{k=0}^{N+1}b_{\ell k}v_k\right\|^2,
 \qquad v=(x_0,g_0,\dots,g_N).
$$

`multipliers` encodes $(i,j,\lambda_{ij})$ and `squares` encodes $(c_\ell,b_\ell)$. Each example contains $(x_i,f_i,e_i)$ in **unscaled** units, plus a Gram factor. `src/replay.py` validates the domain, auxiliary balance, active branch, both scalar trajectories when $p>0$, feasibility, objective and complementary slackness. It uses `certificate.expand` to check every coefficient of the identity using the original curvatures. It does not use the weight generator to reconstruct the answer. A constant common rescaling of $A,C$ by the same factor and of $B,D$ by its reciprocal leaves all multipliers unchanged. `certificate.history` uses $A_1=1$ while the note uses $v_1=1$.

Rational numbers are strings. Lists are polynomials in increasing degree in the root in `root`. A sign-changing rational interval guarantees existence by continuity. Zero polynomial remainder modulo the defining polynomial proves equality. Division checks invertibility by the polynomial Euclidean algorithm. A sign must be separated from zero by exact rational interval arithmetic, refining within nested sign-changing intervals. For soundness it is enough that all tests hold at some common root in the final interval. For the actual switch equations uniqueness also follows from monotonicity in the prescribed parameter range.

### Pure rational duals

[The 16 individual certificates](../results/rational) include the five numerical reruns, four pairs bracketing switches within $2^{-64}$, a very small step, $p=0$ and $p<0$. [The compressed JSON Lines file](../results/grid.jsonl.gz) has one record per row of the full solver CSV, in order. It has 678 records for 677 distinct parameter triples, with 321 progress, 355 oscillatory and two tie records. The stored weights have the normalization

$$
 \|x_0\|^2-d^2\|e_N\|^2
 = \sum_{i\ne j}\lambda_{ij} Q^{\rm raw}_{ij}
   +\langle Z,G\rangle,\qquad Z\succeq0.
$$

The matrix inner product here is the trace pairing. The rational checker reads just the parameters, target, branch and multipliers. It tests the target, positivity and exact flow balance, reconstructs the attaining example and independently evaluates its original slacks. It forms $Z$ with integer arithmetic after multiplying by a positive common denominator. In particular it never uses a solver-supplied PSD matrix.

For strict interior branches the scalar example yields an exact null vector with first coordinate one. Every vector splits into a multiple of this vector and a vector with first coordinate zero. It is enough to show positivity on that complement. `src/rational_check.py` verifies every leading principal minor on the complement by symmetric fraction-free Bareiss elimination, checking exact divisibility and signs. For ties and the extra case $\kappa=0,h=2$ it checks the entire rank-one matrix against $(x_N-e_N)^2$ instead. The [full report](../results/grid.json) records 73,818 positive weights and a largest pivot length of 125,910 bits. `bits` is a generation diagnostic and has no role in acceptance.

## 6. Constructing rational weights off the switch

Proposition 8 in the note proves existence by density in a rational affine space. The generator `src/rationalize.py` makes that step constructive on the grid. Reuse $y,u$ from §2. Let $M$ be the out-Laplacian restricted to indices $0,\ldots,N$, with diagonal the total outgoing weight including the star. Off-diagonal entries are $-\lambda_{ij}$. Set $\lambda_{N*}=d$, with all other outgoing edges to the minimizer zero. Set the incoming weights $\lambda_{*j}$ to the column sums of $M$. The function-value coefficients cancel and

$$
 \sum_{i\ne j}\lambda_{ij}Q^{\rm raw}_{ij}
 =2(1-\kappa)\sum_{i,j=0}^N M_{ij}\langle y_i,u_j\rangle .
$$

Consider a scalar sequence satisfying $u_{i+1}+y_{i+1}=-r u_i+p y_i$. For the slack matrix to annihilate the chosen example, it suffices that the first variation of the residual quadratic vanish in every direction.

* **Progress.** Scale the attaining trajectory to $u_i=1$, $y_i=h S_{N-i}(p)$. At this point $x_0=d$, $e_N=1$. The identity
  $x_0=p^{-N}(y_N+u_N)+(p+r)\sum_{j<N}p^{-j-1}u_j$
  follows by unwinding the recursion. Using $M\mathbf 1=d\,\mathbf e_N$, with $\mathbf e_N$ the final coordinate vector, the first variation vanishes if
  $$(M^\top y)_j=hd\,p^{-j-1}\ (j<N),\qquad (M^\top y)_N=-d y_0.$$
  Modify the off-diagonal weights in row $N-1$ using $y_{N-1}=h/p$. This fixes every column equation except $N-1$. The sum identity gives the last one because $y_N=0$.
* **Oscillation.** Take $y_i=0$, $u_i=(-r)^i$. Here $x_0=1$ and $d^2 e_N=(-r)^{-N}$. Expanding $x_0-(-r)^{-N}e_N$ by the recursion yields the required equations
  $$(Mu)_i=-h(-r)^{-i-1}\ (i<N),\qquad (Mu)_N=(-r)^{-N}.$$
  Adjust one adjacent outgoing edge in each row, using $u_i-u_j\ne0$ for adjacent indices.

The generator first uses decimal bisection to approximate balanced weights. It rounds to dyadics, imposes the equations exactly, then accepts only if the independent rational verifier succeeds. On this grid 48, 96, 192 or 384 bits sufficed away from exact constructions. This is empirical precision information. There is no uniform 384-bit sufficiency claim.

## 7. Stress tests

* [Boundary report](../results/stress.json) records 586 exact scalar cases, including $N=0$, $h=0,1,2$, $\kappa=0,1$, $p=0$, negative $p$, $h=2/(1+\kappa)$, extreme ratios and both sides of switches. The code cross-multiplies or evaluates the printed expression wherever defined. Another 105 tests verify the [calculator](../src/evaluate.py) by independently comparing the two branches at the rational endpoints of a switch bracket. They parse the displayed decimal endpoints back into fractions and check the enclosure, including scaled and signed outputs. The cases use $N=1,2,3,7,20$, seven curvature ratios up to and including 1 and three decimal precisions.
* Seventeen rational Householder-rotated examples include twelve genuine mixed equality cases in dimensions 2, 5, 13 and 37. Five other runs have distinct nonoptimal breakpoints. The tests verify directed interpolation on all samples, including the minimizer.
* The square verifier rejects five deliberately corrupted inputs, including one coefficient perturbed by $10^{-25}$. The test also gives the strict negative-history example in §4.
* [Joint comparison tests](../results/comparison.json) use 240 nonseparable objectives made from a quadratic and seven squared positive parts in nonorthogonal directions. The rank-one curvature increments have total operator norm at most $1-\kappa$. These tests cover dimensions 2, 5, 13 and 31, with 9,200 ordered sample pairs and 128 runs in which the number of active terms changes. All 240 check the norm bound. The 144 progress-side runs also check the joint region by clearing square roots in the two caps. A further 300 scalar constructions test sufficiency, including the gradient, gap and proximal-gap optima.

* [Stability tests](../results/stability.json) run two nonmaximizing trajectories at all 33 explicit input triples. One uses nonorthogonal squared positive parts. The other takes an orthogonal sum of a maximizer and a quadratic with strictly intermediate curvature. The 66 tests comprise 20 progress, 26 oscillatory and 20 switch runs, including algebraic parameters. Direct arithmetic checks the retained nonnegative terms in (A.1), strict-branch recurrence errors or the four-point identity, projection to orthogonal modes, and the terminal norm of the reconstructed example. The position check uses $(a+b)^2\le 2a^2+2b^2$ to avoid square roots. Sixteen additional comparisons use both sides of the rational switch $N=2,\ \kappa=3/8,\ h_*=4/3$ with offsets from $2^{-10}$ through $2^{-128}$ to check the divergence of the stability constant. The finite tests do not replace the asymptotic proof.

These checks exercise delicate cases in the formulas. The universal claims rest on the analytic and formal arguments.

## 8. Nonconstant primitive schedule

Appendix B relates the history inequality to [Zhang and Jiang, (3.1)](https://arxiv.org/pdf/2611.05242#page=5). At $\kappa=1/4$ the one-step schedule $52/45$ has $\sigma=13/8$. Their Theorem 3.6 joins two of these blocks with step $53/32$. The resulting schedule has $\sigma=19/2$, as do three steps of $4/3$. The factor for the final gradient norm is $2/21$ in both cases. The corollary in the appendix gives equality of **all** attainable terminal gradient-norm and gap pairs.

The [search script](../src/discover_primitive.py) starts from the telescoped slack in (B.1), subtracts nonnegative multiples of the twelve directed interpolation expressions on the iterates, and matches the function values. The remaining symmetric matrix must annihilate $(27/8,12/5,45/32,1)$, the scalar Huber gradient trajectory normalized by its last entry. These linear constraints leave six free variables. We maximize a common lower bound on the multipliers and the smallest eigenvalue of the gradient submatrix obtained by deleting index zero. The [floating-point solution](../results/numerical/primitive_search.json) has margin about $-2.16\cdot10^{-9}$. Rounding only the six free coordinates to tenths and solving the remaining equalities exactly gives the [rational witness](../results/primitive.json). Symmetric elimination produces a positive semidefinite residual of rank two.

In the units $L=1$ with $Q_{ij}$ as in (2.1) at curvatures $\kappa,1$, the seven nonzero coefficients in order $01,10,12,13,23,31,32$ are
$$
 (21/8,\ 45/32,\ 39/8,\ 45/8,\ 42,\ 63/10,\ 171/5).
$$
To their weighted sum add
$$
 \frac{1136}{2025}\left\|e_0-\frac{45}{32}e_1\right\|^2+
 \frac{18176}{2025}\left\|e_2-\frac{45}{32}e_3\right\|^2 .
$$
The result is the left side of (B.1) minus its right side. The [independent checker](../src/primitive_check.py) uses polarization to compare all 15 Gram and 4 function-value coefficients. Thus the displayed identity holds for arbitrary vectors in any dimension. It also compares the original definition, (B.1) and the telescoped expression on 155 constant schedules, including negative lower curvatures (2,418 coefficient checks), and directly reproduces 34 scalar terminal pairs on both schedules. Only the appendix on primitive schedules allows a negative lower curvature for the original objective.

## 9. Values and gradients away from the run

[The extension checker](../src/extension_check.py) tests Theorem 12 and Corollary 13 in Appendix C. It uses three rational orthonormal vectors in $\mathbb R^3$, so the history lies in a tilted plane and some queries are off that plane. It projects onto $K$, $Y$ and the convex hull of the vertices of $\Omega$ separately. The nearest-point inequality against every vertex certifies each projection. Direct iteration on the two envelope formulas gives the prescribed points, values and gradients. In particular the tests do not assume that the nearest point in $\Omega$ splits as the sum of the two projections used in evaluating the envelopes.

[Sixteen histories](../results/extensions.json) include strict branches, $p=0$, $p<0$, and both pure and mixed attainments at three rational switches. At 186 query points the two extensions coincide in value and gradient. At 568 others their difference in value is $(1-\kappa)\delta^2/2$ and their gradient difference is $(1-\kappa)(x-\Pi_\Omega x)$, with $L=1$ and $\delta=\operatorname{dist}(x,\Omega)$. Counts are by history and query point.

For each candidate $(t,u)$ in the transformed convex class, the checker returns to the original strongly convex class and evaluates all directed interpolation slacks against the entire history. Their minima in the two directions are exactly $2(1-\kappa)$ times the respective slacks in Corollary 13. It checks every supporting plane in the explicit construction and the gradient ball estimate for 3,026 admissible pairs. It also rejects 1,508 deliberately infeasible pairs, one on each side of the allowed value interval at each query, with a perturbation of $10^{-25}$.
