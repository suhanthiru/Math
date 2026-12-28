# Uniform stability at the qutrit PPT boundary

28 December 2026. **Research draft awaiting independent review.** This note strengthens the distance estimate of [sharp-npt-window.md](sharp-npt-window.md) by removing its dependence on the number of sites. All arguments are analytic. We use the local transfer from [sharp-ppt-margin.md](sharp-ppt-margin.md) and the notation of the two notes. In particular $t=-\alpha,\ t_0=1/3,\ b=2/3$, and
$$
 G_t(C)=q_t(C)-(1-t)^{n-1}(p(C)-t\,l(C)),\qquad g(C)=b^{-n}G_{t_0}(C).
$$
For every complex matrix of rank at most two on any number $n\ge1$ of qutrits,
$$
 \boxed{\operatorname{dist}(C,\mathcal E)^2\le8240\, g(C).}              \tag{1}
$$
Distance is Frobenius. The set $\mathcal E$ consists of positive semidefinite matrices of rank at most two on one site times rank-one orthogonal projectors on every other site, up to overall phase, including zero. A consequence for every $n\ge2$ is
$$
 \boxed{\quad 1/3\le t\le 1/3+1/(360000\,n)
       \ \Longrightarrow\ G_t(C)\ge G_{t_0}(C)/2 .\quad}               \tag{2}
$$
One can take the larger of this interval and the one in the preceding note. This extends the sharp fixed-spectrum formula and the equality cases for large $n$. The all-copy $t=1/2$ endpoint remains open in this work.

## 1. A product test on real Hilbert spaces

Use local Hermitian matrices with the real Frobenius inner product, and a further real two-dimensional factor for the real and imaginary parts of all coefficients in the resulting product basis. The resulting map of a complex matrix $X$ to a real tensor is a real isometry. An elementary real tensor corresponds to a scalar times a product of Hermitian matrices. Multiplying $X$ by a scalar of modulus one acts by an orthogonal transformation on the extra factor.

For a nonzero real tensor put
$$
 P_{\rm sym}=\bigotimes_i (I+F_i)/2,\qquad R=I-P_{\rm sym},\qquad
 F(X)=\|R(X\otimes X)\|^2/p(X)^2,
$$
where $F_i$ swaps the two copies of factor $i$, including the extra factor. Write $F(0)=0$. Denote squared distance to the real elementary tensors, including all scalings, by $d^2$. Then
$$
                    d^2/2\le p(X)F(X)\le 2d^2 .                       \tag{3}
$$
For a unit tensor with largest squared elementary overlap $h$, its acceptance is at least $h^2$. For the other direction we show acceptance at most $(1+h)/2$ by induction. Use a real Schmidt expansion $\sum_i\sqrt{\mu_i}u_i\otimes X_i$ across the first factor, with both families orthonormal. In the symmetric projection the equal-index terms contribute at most $\sum_i\mu_i^2(1+h_i)/2$ by induction, with $h_i$ the corresponding overlaps for $X_i$. Each unordered pair $i<j$ contributes $2\mu_i\mu_j\|P_{\rm rest}(X_i\otimes X_j)\|^2\le\mu_i\mu_j$, since the remaining projection is contained in global symmetry on the remaining factors. The different pairs are orthogonal in the first factor. Sum and use $\mu_i h_i\le h$. The base of one factor is immediate. This proves (3).

We use a uniform second-order estimate. For each $X$ there is a matrix $K(X)$, complex orthogonal to $X$, with
$$
 K(cX)=cK(X),\quad \|K(X)\|_F\le 2\sqrt{p(X)F(X)(1-F(X))}\le\sqrt{p(X)}
$$
for every complex $c$. For every $U$,
$$
 \left|p(X+U)\{F(X+U)-F(X)\}-2\operatorname{Re}\langle K(X),U\rangle\right|
                      \le 4p(U).                                      \tag{4}
$$
For $X\ne0$ take $B=R(X\otimes X)/p(X)$. By completing a square,
$$
 p(V)F(V)\ge 2\langle B,V\otimes V\rangle_{\mathbb R}-p(V)\|B\|^2
$$
with equality at $V=X$. Subtract $p(V)F(X)$ at $V=X+U$. The linear term defines $K$ via
$$
 \operatorname{Re}\langle K(X),U\rangle
   =2\langle B-F(X)X\otimes X/p(X),X\otimes U\rangle_{\mathbb R}.
$$
Global symmetry of $B$ was used. The squared norm of the centered tensor is $F(X)(1-F(X))$. The quadratic terms are at least $-4p(U)$. Applying the same estimate to $I-R$ gives the reverse bound with the same $K$, since its centered tensor changes sign. Invariance of $F$ under complex scalings now gives the stated covariance and complex orthogonality by differentiation, with $K(0)=0$. In particular, for a unit Hermitian local factor $H$ and $U$ orthogonal to the full subspace $H\otimes X'$,
$$
        p(H\otimes X+U)F(H\otimes X+U)
         \le p(H\otimes X+U)F(X)+4p(U).                               \tag{5}
$$
Indeed the initial test has the factor $H$ in both replicas and the linear term vanishes.

## 2. The local slack and a trace estimate

At any one site use the resolution (3) of [sharp-ppt-margin.md](sharp-ppt-margin.md) at $t_0$, choosing its initial basis to maximize $L=(\sum_i\|C_{ii}\|_F)^2-\tau$, where $T=\sum C_{ii}$, $\tau=p(T)$. Denote its weighted sum by $\mathbb E$, and its slices by $C_\alpha$. Set
$$
 \eta=b^{-2}(\mathbb E H_{t_0}(C_\alpha)-bH_{t_0}(C)),\qquad
 x=\mathbb E p(C_\alpha)-bp(C)=(p(C)-\tau)/3.
$$
The proof of (2) of [sharp-npt-window.md](sharp-npt-window.md) gives $L\le4\eta$ in every basis. For $n\ge2$ we have
$$
             g(C)=b^{-1}\mathbb E g(C_\alpha)+\eta.                    \tag{6}
$$
Use §2 there at this one site to choose a positive semidefinite unit $H$ and write
$$
           C=H\otimes X+U,\qquad \langle H,U\rangle_{\rm site}=0,
                 \qquad p(U)\le20\eta.                                \tag{7}
$$
Here the partial inner product contracts the local matrix index. The estimate follows from the uniform bound on $L$ alone.

With $\Pi$ projecting onto $X^\perp$, we claim
$$
        \sqrt{p(X)}\,\|\Pi T\|_F\le\sqrt{6\eta |x|+48\eta^2}.           \tag{8}
$$
In the eigenbasis of $H$ write its eigenvalues $h_i$ and $C_{ii}=a_i V_i$ with $a_i\ge0$, $\|V_i\|_F=1$. Then $X=\sum h_i a_i V_i$. If $X=0$ the claim is automatic. Otherwise
$$
  \left(\sum h_i a_i\right)T-\left(\sum a_i\right)X
        =\sum_{i<j}(h_j-h_i)a_i a_j(V_i-V_j).
$$
Project orthogonally to $X$, use $\sum h_i a_i\ge\|X\|_F,\ |h_j-h_i|\le1$, and apply Cauchy–Schwarz. The squared right side is bounded by $L\sum_{i<j}a_i a_j$, since $L=\sum_{i<j}a_i a_j\|V_i-V_j\|_F^2$ in this basis. Also
$$
     2\sum_{i<j}a_i a_j=\tau-p(C)+L+\sum_{i\ne j}p(C_{ij})
                              \le3|x|+24\eta
$$
by (7). This proves (8).

## 3. A weighted induction

For **all** matrices define $w(V)=1/2+(\sigma_1-\sigma_2)^2/p(V)$, setting $w(0)=1/2$. This lies in $[1/2,3/2]$. For rank at most two, $pw=p/2+\Delta$. By (4) of [sharp-ppt-margin.md](sharp-ppt-margin.md) and $3H_{t_0}=p+\Delta$,
$$
 \mathbb E p(C_\alpha)w(C_\alpha)\ge bp(C)w(C)+|x|/2 .                \tag{9}
$$
In fact the excess in $\mathbb E\Delta$ above $b\Delta$ is at least both zero and $-x$. We also use
$$
                |w(Z)-w(V)|\,\|V\|_F\le 2\|Z-V\|_F.                   \tag{10}
$$
For nonzero matrices take the unit vectors of their singular values. The quadratic form for $w-1/2$ is twice the squared projection onto $(1,-1,0,\ldots)/\sqrt2$. The operator norm of the difference of the two unit-vector projections equals the sine of their angle. Multiplying this sine by $\|V\|_F$ gives at most the Euclidean distance between the unnormalized singular-value vectors, bounded by $\|Z-V\|_F$ by the singular-value trace inequality. Zeros cause no problem.

We will show
$$
                       p(C)w(C)F(C)\le510\,g(C).                      \tag{11}
$$
Write $C_\alpha=c_\alpha X+U_\alpha$ with $c_\alpha$ the corresponding local coefficient of $H$. Use (4) with input $c_\alpha X$, multiply by $w(C_\alpha)$ and replace this weight in the linear term by $w(X)$. The change costs at most $4p(U_\alpha)$ by (10) and $\|K(X)\|_F\le\|X\|_F$. The quadratic remainder costs at most $6p(U_\alpha)$. If $c_\alpha=0$, the same lower estimate with $F(X)$ holds directly, since $p(C_\alpha)=p(U_\alpha)$. Thus
$$
 \mathbb E pwF(C_\alpha)
 \ge (bp(C)w(C)+|x|/2)F(X)
       +2w(X)\operatorname{Re}\langle K(X),\mathbb E\bar c_\alpha U_\alpha\rangle
       -10p(U),
$$
where $pwF(V)$ denotes $p(V)w(V)F(V)$, and $\mathbb E p(U_\alpha)\le p(U)$ since the resolution sums to $Q$.

By that same resolution,
$$
 \mathbb E\bar c_\alpha U_\alpha
   =-\tfrac13\operatorname{Tr}(H)\big(T-\operatorname{Tr}(H)X\big).
$$
The absolute linear contribution is at most
$$
 2\sqrt3\sqrt{F(X)}\sqrt{6\eta|x|+48\eta^2}
           \le \tfrac12 F(X)|x|+60\eta
$$
by orthogonality, (8), $\operatorname{Tr}H\le\sqrt3$, and completing a square. In the last bound the mixed term costs $36\eta$ and the other at most $24\eta$. Applying (5), $bw(C)\le1$ and (7) now gives
$$
              \mathbb E pwF(C_\alpha)\ge b\,pwF(C)-340\eta.            \tag{12}
$$
Indeed $14\cdot20+60=340$. Thus (6) proves (11) by induction since $340/b=510$.

For the base $n=1$, $g=(l-|\operatorname{Tr}C|^2)/2$. After rotating the trace to be nonnegative, replace the right singular vectors of $C$ by the left ones to obtain a positive matrix. The squared distance is $\sum_i 2\sigma_i^2(1-\operatorname{Re}\langle u_i,v_i\rangle)\le 2\sqrt l(\sqrt l-|\operatorname{Tr}C|)\le4g$, where $u_i,v_i$ are the singular vectors. Apply (3) and $w\le3/2$. This proves the base as well as (1) at one site.

## 4. Restoring positivity and proving the interval

By (3) and (11), $C$ is within squared distance $2040 g(C)$ of a scalar times a product of Hermitian matrices. Truncate the latter to rank two by retaining two eigenvalues largest in absolute value. They may be chosen to differ at just one site $h$, since the absolute eigenvalues are products. In the zero case take any such support. The error of this truncation has norm at most the preceding distance, by the rank assumption on $C$. Hence the squared loss from projecting $C$ onto the subspace of matrices with fixed rank-one projectors on all spectators and a free active matrix at $h$ is at most $8160g(C)$.

Apply (7) separately at $h$ and contract with these spectator projectors. The resulting active matrix has rank at most two and is within squared distance $20\eta\le20g(C)$ of a scalar times a positive semidefinite matrix. Truncate this approximation to rank two at a cost of at most a factor four in squared error. The residual is orthogonal to the previously discarded spectator component. Adding $8160g+80g$ proves (1).

For (2) use (1) in place of (3) in [sharp-npt-window.md](sharp-npt-window.md), choosing a closest $Y\in\mathcal E$ (the unit directions form a compact set). Then $b^{n-1}p(C-Y)\le12360G_{t_0}(C)$. Equations (4)–(6) of that note apply verbatim. With $\lambda=3t-1$, the lower bound on $G_t$ is $G_{t_0}$ times at least
$$
 1-n\lambda-98884((1+\lambda/2)^n-1)-12360\lambda.
$$
If $n\lambda\le1/120000$, the binomial difference is at most $0.51 n\lambda$ as before. Then $1+98884(0.51)+12360/2<60000$, giving (2). All estimates use only the analytic transfer and elementary matrix inequalities.


## 5. Finite controls

Run **python -B check_uniform_stability.py** with assertions enabled, NumPy and the two companion scripts. The real product test is evaluated by all subsystem flattenings, with the phase factor included. The script uses 50 complex, perturbed, signed, product and zero examples on two to three sites. It checks (4)–(6), (8)–(12), the linear cancellation and several component estimates. The maximizing basis in §2 is used only for the existence proof. The numerical controls use a fixed basis for the adaptive resolution and directly bound the two local errors for (8) and (12), as explained in the script. The largest numerical discrepancy or negative slack in check_uniform_stability.log was below $1.91\cdot10^{-13}$. The uniform bound uses the analytic argument above.
