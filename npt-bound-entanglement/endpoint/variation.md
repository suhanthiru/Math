# From cubic conditional-plane tests to local thickness

28 December 2026. This strengthens Section 3 of [conditional-planes.md](conditional-planes.md). All dimensions and all copy counts $n\ge2$ are allowed. The four-qutrit consequence is
$$
               R(V)\ \ge\ \frac{\min_i t_i}{7\,710\,000},\qquad
               t_i=1-\lambda_1(\rho_i)-\lambda_2(\rho_i),                 \tag{1}
$$
where $\rho_i$ has trace one. Equivalently $R(V)\ge\nu(V)/15\,420\,000$ if $\nu$ is the smallest third eigenvalue of a partial trace of the trace-two plane projector. No assumption on the Werner endpoint is used. The estimate alone gives no Werner sign.

## 1. Sizes of the conditional minors

Take the normalized frame $a$ of a two-plane $V$, including its column qubit $Q$. The physical dimensions are from 2 to $d$. Write $\mathsf A,\mathsf S$ for the alternating and symmetric projections on **three** slots, and $P^\pm$ for the corresponding projections on the first two slots. Use
$$
 R_{ij}=\left\|\mathsf A_i(I-\mathsf A_j)\prod_{\ell\ne i,j}\mathsf S_\ell
                         \,a^{\otimes3}\right\|^2,\qquad R=\sum_{i\ne j}R_{ij}.
$$
Products over sites exclude $Q$. Fix $i$, and let $M$ be the $m=n-1$ other physical sites. Contract at $M$ against a tuple $z$ of covectors. The two columns of the resulting matrix $U_z$ give $h(z)=U_z[:,1]\wedge U_z[:,2]$. Use exterior norms in which the ordered increasing basis wedges are orthonormal. Write $\|\cdot\|_c$ for the induced symmetric coefficient norm in each covector separately, summing squared norms over output coordinates. Then
$$
 \|U\|_c=1,\qquad \|h\|_c^2=w_i
     =\left\|P_Q^-P_i^-\prod_{\ell\in M}P_\ell^+a^{\otimes2}\right\|^2 .
$$
Take a second tuple $y$. For $C\subset M$, let $s_C$ use $y$ on $C$ and $z$ elsewhere. Define
$$
       G_C=h(z)\wedge U_{s_C},\qquad g_C=\|G_C\|_c .
$$
The wedge with a matrix is taken on each column. Two useful normalizations are
$$
              g_{\{j\}}^2=\tfrac32 R_{ij},\qquad
              g_M^2\ge w_i t_i .                                               \tag{2}
$$

For the first equality, put $\Phi=\mathsf A_i\prod_{\ell\ne i,j}\mathsf S_\ell\,a^{\otimes3}$. After $P_j^+$ the $Q$ slots 1 and 2 must be alternating by global symmetry. Selecting the two ordered column labels 1 and 2 takes half of the squared norm. Passing from the orthogonal alternation at $i$ to exterior coordinates contributes a factor 6. This gives $g_{\{j\}}^2=3\|P_j^+\Phi\|^2$. Here $P_j^+$ has the effect of $P_Q^-$ on $\Phi$. For every permutation the $j,Q$ factors together transform by the sign, so $\mathsf S_Q\Phi=\mathsf A_j\Phi$ and $\mathsf A_Q\Phi=0$ by dimension. The three pair transpositions at $Q$ have equal expectations and their sum is $3(\mathsf S_Q-\mathsf A_Q)$. Thus $\|P_Q^-\Phi\|^2=(\|\Phi\|^2-\|\mathsf A_j\Phi\|^2)/2$, giving the equality. For the second relation use independent standard complex Gaussian tuples $z,y$. Conditional on $z$ with $h(z)\ne0$, the mean square wedge against $U_y$ is $\|h(z)\|^2\operatorname{Tr}[(I-\Pi_z)\rho_i]$ where $\Pi_z$ projects onto the two columns. The trace is at least $t_i$. Divide both Gaussian expectations by $2^m$, the factorial normalization of the $z$ covectors.

## 2. Changing groups of covectors

Disjoint nonempty $B,D$ with union $C$ satisfy
$$
 \sqrt{w_i}\,g_C \ \le\
 \sqrt{3^{|B|}6^{|D|}10^{m-|C|}}\,
                   \big(g_B+\sqrt{w_i}\,g_D\big).                             \tag{3}
$$
Indeed write $x=s_B,\ s=s_C$. The pointwise estimate is
$$
 \|h(x)\|\,\|h(z)\wedge U_s\|
 \le \|h(z)\|\,\|h(x)\wedge U_s\|
           +\|h(z)\wedge U_x\|\,\|U_x\|\,\|U_s\| .
$$
For rank two apply the triangle inequality for $(I-\Pi_z)U_s$, then
$\|\Pi_z-\Pi_x\|_{\rm op}=\|(I-\Pi_z)\Pi_x\|_{\rm op}
\le\|(I-\Pi_z)U_x\|_F/\sigma_2(U_x)$ and
$\|h(x)\|=\sigma_1(U_x)\sigma_2(U_x)$. The projector identity follows from principal angles. A vanishing wedge makes the left side zero.

Take Gaussian $L^2$ norms of both sides and divide by the square root of the product of the total degree factorials. All terms have the same multidegrees. Each product of norms becomes the coefficient norm of a tensor product of polynomial outputs with the indicated variable identifications. Such a norm is at most the product of the individual norms, since multiplication is orthogonal symmetrization. For the first right-hand term the second factor uses $x$ as its initial tuple and changes just $D$, so its unmultiplied norm is $g_D$. For the left product there is a lower bound equal to the product of norms divided by the square root of the product of the binomials $\binom{a+b}{a}$ for the two input degrees. To see this, expand the symmetrizers. The within-group permutations give the stated squared contribution. Each other term, modulo within-group permutations, exchanges equal sets of slots between the two inputs and has expectation equal to the trace of a product of positive reductions. This applies to scalar components and one sums over output indices. For $h(x)$ and $G_C$ the shared variables have degree pairs $(2,1)$ on $y_B$, $(2,2)$ on $z_D$ and $(2,3)$ on $z_{M\setminus C}$. This proves (3).

## 3. Recurrence and four sites

For a fixed $m$ and $w>0$ define $L_1=1$. At each $r=2,\ldots,m$ choose any $1\le b<r$ and set
$$
               L_r=\sqrt{3^b6^{r-b}10^{m-r}}
                                  (L_b/\sqrt w+L_{r-b}).
$$
With $w=w_i>0$, average (3) over all partitions of $C$ with $|B|=b$. Induction gives $g_C\le L_{|C|}\sum_{j\in C}g_{\{j\}}/|C|$. Thus by (2) and Cauchy–Schwarz
$$
                \sum_{j\ne i}R_{ij}\ge \frac{2m}{3}\,
                                 \frac{w_i t_i}{L_m(w_i)^2}.                    \tag{4}
$$
The right-hand side extends by zero to $w_i=0$.

By [the single-swap estimate](single-swap.md), the mean of the $w_i$'s is at least $u=((d+2)/(4d))^{m-1}/8$. If all splits use $b=1$, $L_m(w)=A+B/\sqrt w$ for nonnegative constants depending only on $m$. Then $f(w)=w/L_m(w)^2$ is increasing and convex. Its derivative is $w(A\sqrt w+2B)/(A\sqrt w+B)^3$, a nondecreasing function as is seen by differentiation. Hence
$$
                     R\ \ge\ \frac{2mn}{3}\,
                                     \frac{u\min_i t_i}{L_m(u)^2}.              \tag{5}
$$
For other split choices, (4) at the largest $w_i$ always gives the bound in (5) divided by $n$, since $L_m$ is nonincreasing. This permits balanced splits for large $m$.

For four qutrits $u=25/1152$ and $L_3=\sqrt{108}\,(1/\sqrt u+\sqrt{180}(1+1/\sqrt u))$. Upper bounds $6.7883,13.4165,10.3924$ for $1/\sqrt u,\sqrt{180},\sqrt{108}$ respectively give $L_3^2/(8u)<7\,710\,000$ by integer arithmetic. This proves (1).

## 4. Checks

Run check_variation.py using NumPy and the three check modules in the verification bundle. It checks the rational constant, computes the alternating tensors in exterior coordinates and checks (2), all disjoint instances of (3), (4) with balanced splits, and (5) where those splits use $b=1$. The 36 cases in check_variation.log include random planes, qubit planes with spectators and nearby complex perturbations. The discrepancies are below $2\cdot10^{-17}$. These checks are separate from the analytic proof.
