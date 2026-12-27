# A local separation between feature collapse and classifier centering

**Question posed in [the plan](plan.md).** Can two-moment AdamW *attract* unequal, correctly classified features to equal within-class values and a centered simplex, yet leave a nonzero classifier row sum? Here is a sufficient regime and an exact step-size boundary for the limiting linearization. The construction is local and uses a special feature support. It does not predict convergence from generic initialization.

## 1. Model and result

Take $K\ge3$ classes with $n\ge2$ examples each. In the reduced model the feature of example $(k,i)$ is $a_{ki}e_k$ with independent $a_{ki}>0$. The readout $W\in\mathbb R^{K\times K}$ is unrestricted. Train **all** amplitudes and weights by the mean softmax cross-entropy $L$ over $Kn$ examples. Each class uses just its own column of $W$, so the variables split into $K$ independent blocks. In each block order the target logit first. Its variables are $u=(a_1,\ldots,a_n,w_1,\ldots,w_K)$, where $w$ is that column in local order.

Write $g=\nabla L$, use coordinatewise arithmetic, and take $\eta,\lambda,\epsilon>0$, $0\le\beta_1\le\beta_2<1$. The full-batch optimizer starts with $m_0=v_0=0$. At step $t+1$ it sets

$$
m^+=\beta_1m+(1-\beta_1)g,\qquad
v^+=\beta_2v+(1-\beta_2)g^2,\qquad
u^+=(1-\eta\lambda)u-\eta\frac{m^+/(1-\beta_1^{t+1})}{\sqrt{v^+/(1-\beta_2^{t+1})}+\epsilon}.
$$

The limiting map omits bias corrections. By a stationary parameter we mean one that remains constant starting with zero moments under the corrected update, equivalently a fixed parameter of the limiting map with moments $(g,g^2)$.

**Proposition.** Set $r=K-1$. For

$$
0<\epsilon<\frac{\sqrt{Kr/n}}{\lambda K^2}
$$

there is a unique stationary parameter in this positive-amplitude sector. It has identical blocks $(a,\dots,a,p,-b,\dots,-b)$ with $a,p,b>0$. Write $M=a(p+b)$ and $P=(1+r e^{-M})^{-1}$. If $2MP\ge1$, define at that block

$$
H=\nabla^2 L\big|_{\rm block},\quad d_i=|g_i|+\epsilon,\quad \rho_i=|g_i|/d_i,\quad
B_{ii}=\frac{1}{d_i}\left(\frac{1-\beta_1}{1+\beta_1}-\rho_i\frac{1-\beta_2}{1+\beta_2}\right),\quad
\eta_*=\frac{2}{\lambda+\lambda_{\max}(B^{1/2} H B^{1/2})},
$$

with $B$ diagonal. For $0<\eta<\eta_*$ an open neighborhood of parameters with **zero initial moments** stays strictly correctly classified and converges geometrically to this parameter. This includes an open set with positive within-class variance and nonsimplex centered means initially. The limiting map's Jacobian has an eigenvalue $-1$ at $\eta_*$ and a real eigenvalue below $-1$ above it. No nonlinear conclusion at equality is claimed.

At the limit, within-class scatter is zero and the centered means form an exact simplex. Yet $\mathbf 1^\top W=(p-rb)\mathbf 1^\top\ne0$. Thus raw self-duality fails. This separation agrees with the implication NC2 **and** NC3 $\Rightarrow$ NC0 in [Zhao et al., Prop. 2.1](https://arxiv.org/pdf/2602.16642). It does not give full neural collapse.

### Realization as a two-layer ReLU network

Use the $Kn$ coordinate vectors in $\mathbb R^{Kn}$ as inputs, a width-$K$ hidden layer without biases, and initialize the first-layer column for example $(k,i)$ positive at coordinate $k$ and strictly negative elsewhere. With $0<\eta\lambda<1$, the inactive entries have zero data gradients and zero moments. They stay negative at every finite time, shrinking by $1-\eta\lambda$. The active subsystem is exactly the one above. Thus the basin includes an open set of ordinary two-layer weights for this data, on one side of a ReLU boundary. The data encode sample identity, and the initialization supplies the class gates. Nothing here proves that training discovers these gates or that rotating the inputs preserves adaptive dynamics.

## 2. Stationarity, uniqueness and geometry

For constant $u$ the corrected moments after the first update are $g,g^2$. The condition is
$\lambda u=-g/(|g|+\epsilon)$, so $|u_i|<1/\lambda$. As all amplitudes are positive, the target weight has strictly negative gradient and every other weight strictly positive gradient. Hence $w_1=p>0$ and the rest are negative. If one wrong-class weight is larger than another, its gradient is strictly larger by softmax ordering, which contradicts the stationary equation. Thus all are $-b$. Now the magnitude of the negative amplitude gradient is
$r(p+b)/[Kn(\exp(a_i(p+b))+r)]$, strictly decreasing in $a_i$. The stationary equation forces all $a_i$ equal.

Let $q=1/(\exp(M)+r)$. The absolute gradients of an amplitude, the target weight and each other weight are respectively

$$
\frac{r(p+b)q}{Kn},\qquad \frac{ra q}{K},\qquad \frac{a q}{K}.
$$

Put $c=K\epsilon/(a q)$, $U=\lambda(p+b)$ and $A=\lambda a$. Substitution gives

$$
\lambda p=\frac r{r+c},\qquad \lambda b=\frac1{1+c},\qquad
A+\frac{n c A^2}{rU}=1,\qquad
\epsilon=\frac{c A}{\lambda K(\exp(AU/\lambda^2)+r)}.
$$

For every $c>0$ the quadratic has one positive solution. Both $U$ and $A$ decrease strictly in $c$. Also $cU$ increases strictly to $K$. Rewriting the quadratic as $(cA)/c+n(cA)^2/(r cU)=1$ shows $cA$ increases strictly from zero to $\sqrt{rK/n}$. Consequently the last expression increases continuously from zero to the stated threshold. This proves existence and uniqueness, also ruling out positive-sector stationarity at or above the threshold.

With $C=I-\mathbf1\mathbf1^\top/K$, centered means as rows are $aC$, their Gram matrix is $a^2 C$ and $W=(p+b)I-b\mathbf1\mathbf1^\top$. Since $r>1$, $p-rb=r[(r+c)^{-1}-(1+c)^{-1}]/\lambda<0$. Centering across rows gives $CW=(p+b)C$ and restores exact alignment without changing softmax probabilities. The raw row sum remains bounded away from zero along sufficiently close trajectories by continuity.

**Normalization detail.** The readout here has a finite nonzero limit, so vanishing normalized row sum and vanishing raw row sum are equivalent. More generally, writing $\widehat X=X/\|X\|_F$, a centered mean matrix $M_c$ gives
$\|\mathbf1^\top W\|_2/\|W\|_F\le\sqrt K\,\|\widehat W-\widehat M_c\|_F$.
This bounds the relative quantity directly. Inferring absolute decay from this bound requires control of the scale. For example, $W_t=tC+\mathbf1v^\top$ for fixed nonzero $v$ and $M_c=C$ has normalized alignment error tending to zero while $\mathbf1^\top W_t=K v^\top$. This is an algebraic caution about applying the implication outside the bounded setting, not a claimed optimizer trajectory.

## 3. Curvature at the proposed limit

For one example, decompose a readout perturbation into a common shift, a change of target-minus-average-wrong gap $\delta=p+b$, and zero-sum deviations among wrong logits. Common shifts vanish from the loss. The deviations have zero mixed second derivatives with $(a_i,\delta)$ by permutation symmetry at equal wrong logits, and nonnegative curvature by convexity in the logits. The remaining term is $\ell(a_i\delta)$ with $\ell(s)=\log(1+r e^{-s})$. In the $(a_i,\delta)$ plane the Hessian at the proposed limit has diagonal entries $\delta^2\ell''$ and $a^2\ell''$, cross entry $M\ell''+\ell'$, and determinant

$$
-\ell'(2M\ell''+\ell')=(1-P)^2(2MP-1).
$$

So $2MP\ge1$ makes each example Hessian positive semidefinite, hence $H\succeq0$ after summation and scaling. This is a sufficient regime for the stability argument, not a claimed necessity for attraction.

## 4. Discrete stability with unequal coordinate gradients

This step distinguishes attraction from mere stationarity. [Su, Chen & Liu, §3 and App. A.6](https://arxiv.org/pdf/2611.11526) discuss this distinction and scalar discrete stability. We give the matrix argument here. It uses only $H\succeq0$, all $g_i\ne0$, positive decay and epsilon, and the indicated ordering of betas.

Use coordinates $x=\Delta u$, $y=\Delta m$, $s=\Delta v/(2g)$ at the stationary state. The limiting linearization is

$$
y^+=\beta_1y+(1-\beta_1)Hx,\quad s^+=\beta_2s+(1-\beta_2)Hx,\quad
x^+=(1-\eta\lambda)x-\eta\,\operatorname{diag}(1/d_i)(y^+-\rho\odot s^+).
$$

For an eigenvalue $|z|\ge1$, moment elimination is valid and $x\ne0$. With $T_j(z)=(1-\beta_j)z/(z-\beta_j)$,

$$
\left[H+\operatorname{diag}\left(d_i\frac{\lambda+(z-1)/\eta}{T_1(z)-\rho_iT_2(z)}\right)\right]x=0. \tag{1}
$$

We use (1) on the unit circle and negative real ray, where the denominators below are nonzero. At $z=1$ the matrix is positive definite. At $z=-1$ it is $H-(2/\eta-\lambda)B^{-1}$. This is negative definite below $\eta_*$ and singular at equality. Above $\eta_*$ its largest eigenvalue is positive. For real $z\le-1$ each $T_1\ge T_2>0$ and the matrix tends to negative definiteness as $z\to-\infty$. By continuity there is a singularity below $-1$, and back substitution supplies the eigenvector.

To exclude all other unit-circle points for $0<\eta<\eta_*$, conjugate if necessary and set $w=(z-1)/(z+1)=i t$, $t>0$, $c_j=(1+\beta_j)/(1-\beta_j)$ and $k_0=2/\eta-\lambda>0$. Then $T_j=(1+w)/(1+c_j w)$. Take the Hermitian inner product of (1) with $x$. The diagonal contribution is

$$
\frac{(\lambda+i k_0 t)(1+i c_1t)}{1+t^2}
\sum_i d_i |x_i|^2\frac{1+i c_2t}{(1-\rho_i)+i(c_2-\rho_i c_1)t}.
$$

The prefactor has argument strictly between $0$ and $\pi$. In the sum every nonzero term has positive real part and nonpositive imaginary part, since $c_2(1-\rho_i)-(c_2-\rho_i c_1)=\rho_i(c_1-c_2)\le0$. Thus the product cannot be zero or a negative real number. It cannot cancel $x^*H x\ge0$.

Finally replace $H$ by $\tau H$ in the linearization for $0\le\tau\le1$, holding $d,\rho$ fixed. The boundary test stays strict throughout. At $\tau=0$ the eigenvalues are $1-\eta\lambda,\beta_1,\beta_2$, all inside the unit disk. By continuity no eigenvalue escapes. This proves the stated sharp Schur boundary for the limiting map.

### Small steps outside the positive-semidefinite regime

There is also a local attraction result **throughout the stationary range of epsilon**, without requiring $2MP\ge1$, if the fixed step is sufficiently small (depending on the parameters). This extension even permits either ordering of the two betas in $[0,1)$. It gives no explicit sharp step boundary when $H$ is indefinite.

At the stationary block let $D_0=\operatorname{diag}(\epsilon/d_i^2)$. We first prove $H+\lambda D_0^{-1}\succ0$. For amplitude perturbations $\xi_i$ and readout perturbations $\zeta_j$, the class-block Hessian quadratic form has a positive-semidefinite softmax covariance part plus

$$
\frac{2}{Kn}\sum_{i,j} r_{ij}\xi_i\zeta_j,\qquad r_{ij}=\mathrm{softmax}(a_iw)_j-\mathbf1_{j=1}.
$$

Use $2|\xi_i\zeta_j|\le (|w_j|/a_i)\xi_i^2+(a_i/|w_j|)\zeta_j^2$. Each product $r_{ij}w_j$ is negative, and $r_{ij}$ has constant sign over examples for fixed $j$. Consequently the sums of absolute contributions equal the absolute gradient coordinates, giving
$H\succeq-\operatorname{diag}(|g_i|/|u_i|)$ in the full block indexing. By stationarity $|g_i|/|u_i|=\lambda d_i<\lambda d_i^2/\epsilon$. This proves the strict bound. It follows that $A_0=\lambda I+D_0H$ has positive real eigenvalues, by similarity to $D_0^{1/2}(H+\lambda D_0^{-1})D_0^{1/2}$.

Suppose a sequence of positive steps decreasing to zero had Jacobian eigenvalues $z$ of modulus at least one. At zero step the position is unchanged and the remaining diagonal blocks have eigenvalues $\beta_1,\beta_2$. Thus $z\to1$ by continuity of the spectrum. Direct elimination of the moments, before division in (1), shows that $(1-z)/\eta$ is an eigenvalue of

$$
\lambda I+\operatorname{diag}\left(\frac{T_1(z)-\rho_i T_2(z)}{d_i}\right)H \longrightarrow A_0.
$$

Therefore $\nu=(1-z)/\eta$ stays bounded and has real part bounded below by a positive constant. This contradicts $|z|^2=1-2\eta\operatorname{Re}\nu+\eta^2|\nu|^2\ge1$ at small steps. The same bias-correction argument below applies.

## 5. Bias correction and an open basin

After the first update use corrected moments as state variables. From time $t\ge1$ their recursions have the same form with $\beta_j$ replaced by $\beta_j(1-\beta_j^t)/(1-\beta_j^{t+1})$. These converge to $\beta_j$. All these maps have the common fixed state $(u_*,g_*,g_*^2)$. They converge in $C^1$ on a small closed ball there because all stationary gradient coordinates are nonzero and second moments stay positive on that ball.

A Schur matrix $J$ is a strict contraction in a suitable norm, for instance the norm induced by $\sum_{l\ge0}(J^l)^\top J^l$. By continuity, in a smaller ball every sufficiently late corrected map is a contraction with the same constant below one. The first step from zero moments sends $u_*$ exactly to the common state. By continuity of the first and finitely many subsequent steps, a neighborhood of $u_*$ reaches that ball while staying positive and correctly classified, and then converges geometrically. Perturb two amplitudes in one class to give it positive scatter and a different mean length. For $K\ge3$ distances between its mean and other means now differ from distances among untouched means. These strict inequalities persist in an open subset. This proves attraction from initially noncollapsed features.

## 6. Matched-loss momentum control

For the same $M$ put $\alpha=\sqrt{r/(Kn)}$ and choose coupled SGD decay $\lambda_S=q\alpha$. At $a_S=\sqrt{M\alpha}$ and $\delta_S=M/a_S$, set $p_S=r\delta_S/K$ and $b_S=\delta_S/K$. Direct substitution into the three gradients gives $g+\lambda_S u=0$. This has the same loss, zero scatter and simplex defect, and **zero** row sum. For momentum $0\le\mu<1$ the local heavy-ball characteristic polynomial in an eigenmode $h$ of the regularized Hessian is $z^2-(1+\mu-\eta h)z+\mu$. Here $h>0$ by §3 and positive decay. Both roots are inside the unit disk for $0<\eta h<2(1+\mu)$ by the quadratic Schur test. The unregularized classifier data gradients always sum to zero across classes, so the raw row sum follows this scalar recurrence with $h=\lambda_S$ even far from this equilibrium.

The decay coefficients in this control are deliberately **different** to match a stationary margin. The dense experiments separately compare identical coefficients. See [reduced.py](reduced.py) for the numerical checks and [the report](report.md) for their scope.
