# A sharp Werner minimum on a universal parameter interval

28 December 2026. **Research draft awaiting independent review.** This note combines dimension-free stability of the first-order inequality, permutation averaging and a split into diagonal and off-diagonal matrix units. It deduces a universal interval from the existence of any NPT undistillable Werner source. The numerical choices use [Faisal, arXiv:2611.34921v2, Theorem 1 and Table I](https://arxiv.org/pdf/2611.34921v2#page=3), or, on a smaller interval, the elementary dimension-eight example of Theorem 2(b) of the same paper. These are external inputs. We do not audit the Table I certificate.

## 1. Result

On any finite tensor product of local dimensions at least two, let $C$ be complex of rank at most two. Denote $p=\|C\|_F^2,\ l=\|C\|_1^2$ with nuclear 1-norm and set
$$
 q_t(C)=\sum_{J\subseteq[n]}(-t)^{|J|}\|\operatorname{Tr}_J C\|_F^2,\quad
 z=\frac{t}{1-t},\qquad Q_z(C)=\frac{q_t(C)}{(1-t)^n},\quad
 G_z(C)=Q_z(C)-(1+z)p+z l.
$$
For the first-order slack $\mathcal H=(n-1)p+l-\sum_i\|\operatorname{Tr}_i C\|_F^2$ we get
$$
  \boxed{0\le t\le\frac1{5000001}
          \quad\Longrightarrow\quad G_z(C)\ge\tfrac z2\,\mathcal H(C).} \tag{1}
$$
Both the parameter and the coefficient are independent of the copy count and all local dimensions. In particular the exact minimum at fixed singular values in this interval is $(1-t)^{n-1}(p-tl)$, attained for $t>0$ exactly by the set $\mathcal E$ in [han-stability.md](han-stability.md). These are positive semidefinite rank-at-most-two matrices on one site times rank-one orthogonal projectors elsewhere, up to phase. On the Frobenius unit sphere the exact value is $(1-2t)(1-t)^{n-1}$.

The interval is small. It contains NPT parameters $t>1/d$ for sufficiently large equal dimensions. For fixed qutrits it is superseded by [fixed-sharp-interval.md](fixed-sharp-interval.md). It does not increase the undistillability threshold from the source literature or resolve the all-copy $t=1/2$ question. The target is the sharp trace-norm curve in [Mishra–Senthilkumar, §9](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1215-L1224).

## 2. Separating a bounded remainder

Put $S_z=I+z(I-F)$ on each local pair, $F$ its swap. Partial transposition of the product gives the form of $Q_z$ under ordinary matrix vectorization. Fix a closest $Y\in\mathcal E$ to $C$, and work in local bases diagonalizing $Y$ after removing a common phase. By [han-stability.md, (2)](han-stability.md),
$$
                   E=C-Y,\qquad p(E)\le616\,\mathcal H(C),
                      \qquad\operatorname{rank}E\le4.                 \tag{2}
$$
Let $D=\sum_i |ii\rangle\langle ii|$ in the chosen local basis and split
$$
 B=(I-D)/2,\qquad A_z=(D+S_{2z})/2,\qquad
 S_z=A_z+B,\qquad T_z=A_z-B=D+z(I-F).
$$
Write $R_z$ for the quadratic form of the partially transposed product of the $T_z$, and $L_z=Q_z-R_z$. The operator of $L_z$ annihilates $Y$, since every term in the difference contains a factor $B$ acting on a diagonal matrix. Hence $L_z(E)=L_z(C)$.

The eigenvalues of the physical $T_z$ are $1,0,2z$ on the diagonal, symmetric off-diagonal and alternating subspaces. Its tensor eigenbasis is fixed. Write $R'_0$ for the derivative with respect to $z$ at zero. Then for $0\le z\le1/2$,
$$
 0\le L_0(C)=L_0(E)\le p(E),\quad |R'_0(E)|\le 8p(E),\quad
 |R_z(E)-R_0(E)-zR'_0(E)|\le16 z^2p(E).                               \tag{3}
$$
Indeed $R_0$ measures the squared norm of the diagonal. The physical derivative has operator norm at most two and the higher-order remainder at most $4z^2$, since only the eigenvalues $(2z)^j,\ j\ge2$, remain. Use trace duality with the partial transpose of the vectorized rank-one projector of $E$, of trace norm $l(E)\le4p(E)$.

## 3. The full hierarchy controls the Taylor remainder

Suppose there is an undistillable Werner source with expectation of negative swap $\rho>0$. Take $0<\rho\le1/2$ by dilution if necessary and put $\theta=1/\rho,\ c=\theta-1$. For the cycle inequalities, one can pad all dimensions by zeros to a common dimension at least that of the source. Embedding and averaging give a Werner input with the same $\rho$ there, by [Faisal, Lemma 1](https://arxiv.org/pdf/2611.34921v2#page=5). Padding preserves the scalar forms under consideration.

Set $f(w)=L_{w/2}(C)$. Expand the difference of tensor products of $A_{w/2}+B$ and $A_{w/2}-B$. Only terms with oddly many $B$'s occur, all positively. Expand each $A_{w/2}=(D+S_w)/2$. Resolve the separable $B,D$ into matrix units. This expresses $f(w)$ as a nonnegative linear combination of normalized Werner forms $Q_w$ on slices still of rank at most two. Consequently [cycle-margin.md, (1)](cycle-margin.md) at the origin in the all-ones direction gives
$$
                   a_k=[v^k](1+v)^{k\theta-1}f(v)\ge0
                                        \quad (k=0,1,2,\ldots).          \tag{4}
$$
Empty slices contribute nonnegative constants. The case $k=0$ follows from (3).

For $0<w<1/c$ we have the exact expansion
$$
                   \frac{f(w)}{1-cw}
              =\sum_{k\ge0} a_k\left(\frac{w}{(1+w)^\theta}\right)^k. \tag{5}
$$
For a direct proof use Cauchy's coefficient integral on a circle of radius $R$ with $w<R<1/c\le1$. Set $u=w/(1+w)^\theta$. Since $x/(1+x)^\theta$ is increasing on $(0,1/c)$, we have $u(1+R)^\theta<R$. The binomial branch centered at zero is analytic in the circle. Summing the geometric series in the integral gives the integrand
$$
                        \frac{f(v)}{(1+v)(v-u(1+v)^\theta)}.
$$
By Rouché's theorem the second denominator factor has just one zero inside, namely $w$. The residue is the left side of (5).

Retain the first two nonnegative terms of (5). With $w=2z$ and $b=(1-2cz)/(1+2z)^\theta$, we get
$$
 L_z(C)\ge [1-2cz(1-b)]L_0(C)+b z L'_0(C).                            \tag{6}
$$
Indeed $a_1=cL_0(C)+L'_0(C)/2$. Also $0\le b\le1-z$ and $1-b\le(4c+2)z$ for $0\le2z<1/c$, since $c\ge1$ and $(1+2z)^{-\theta}\ge1-2\theta z$.

## 4. Cancellation at the minimizing product

Write $w_0=\|Y\|_1$, and denote its positive active matrix by $Y_h$. At each spectator use the rank-one support line and its orthogonal complement. On the block where $j$ spectators are in the orthogonal complements, define the active factor of $V_z$ for $w_0>0$ by
$$
              I \ (j=0),\qquad
    (-z)^j(I-Y_h/w_0)+(-z)^{j-1}Y_h/w_0\ (j\ge1).
$$
Use the identity on each spectator block and take $V_z=0$ if $Y=0$. Use the polynomial values at zero. For $0\le z\le1$, $V_z$ is a contraction and $\langle V_z,Y\rangle=w_0$. Its eigenvalues at $j\ge1$ are convex combinations of the two signed powers, with coefficients independent of $z$. In particular $(V_z-(1-z)V_0)/z$ for $z>0$ is also a contraction with the required pairing. Indeed the constant power gives one after this change and the higher powers have moduli at most one after division by $z$.

Let $D_z=l(C)-l(Y)-2w_0\operatorname{Re}\langle V_z,E\rangle$. By trace duality and the preceding contraction,
$$
           D_z\ge (1-z)D_0\ge0 .
$$
The quadratic operator applied to $Y$ gives $(1+z)Y-zw_0 V_z$ by multiplication at each site. Expansion around $Y$ therefore yields
$$
           G_z(C)=L_z(C)+R_z(E)-(1+z)p(E)+zD_z.                       \tag{7}
$$
We have $G_0=0,\ G'_0=\mathcal H(C)$ by direct differentiation of the original partial-trace polynomial. Subtract $bz G'_0$ from (7), use $G_0=0$, then (3) and (6). The part $z(D_z-bD_0)$ is nonnegative. This gives
$$
 \begin{aligned}
 G_z(C)&\ge b z\,\mathcal H(C)
                -z[(2c+9)(1-b)+16z]p(E)\\
       &\ge z(1-Kz)\mathcal H(C),\\
 K&=(4c+2)+616\big[(2c+9)(4c+2)+16\big].                            \tag{8}
 \end{aligned}
$$
The term $2c$ comes from (6), and the term 9 bounds $p(E)-R'_0(E)$ in units of $p(E)$. Equation (2) was used only in the final inequality.

For the dimension-eight source in [Faisal, Table I](https://arxiv.org/pdf/2611.34921v2#page=3), $\rho=496/9313$, hence $c=8817/496$, $K=1937606181/961<2500000$. Taking $z\le1/5000000$ gives (1). Alternatively, the source with coefficient $T=6/47$ in that paper's Theorem 2(b) gives $\rho=1/370,\ K=680115990$. Then $z\le1/1400000000$ works using that elementary external premise.

The minimum and equality cases now follow by (2) and direct multiplication. More generally existence of some undistillable NPT Werner state suffices for a nonzero universal sharp interval by (8). Conversely such an interval gives NPT undistillability by choosing a dimension with $1/d$ inside the interval and taking a slightly larger parameter there. The equivalence refers to the existence of an interval, not to its optimal length.


## 5. Controls

Run **python -B check_universal_sharp.py** with assertions enabled and NumPy. It checks both rational parameter choices and 315 coefficients of the identity (5) on individual monomials. The 105 matrix examples in mixed dimensions from two through nine include exact products and perturbations. They compare direct partial traces to the form polynomials, check (3), (4), (6) and (7) and test the lower bounds across three parameters. The maximum numerical discrepancy or negative slack was below $2.38\cdot10^{-14}$ in check_universal_sharp.log. The all-dimension conclusion is analytic. The companion files han-stability.md, uniform-stability.md §1, cycle-margin.md and grouped-margin.md give all internal ingredients.
