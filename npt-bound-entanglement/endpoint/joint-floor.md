# Local filters at a stationary Werner witness

28 December 2026. Necessary conditions for an unrestricted four-qutrit negative. The identities apply more widely. No negative witness is assumed to exist.

Let $M_n=(\mathrm{id}-\tfrac12\operatorname{Tr}(\cdot)I)^{\otimes n}$, $q_n(C)=\langle C,M_n C\rangle$, and $p(C)=\|C\|_F^2$. Write $q'=q_{n-1}$, with the chosen site omitted, and $b'(X,Y)=\operatorname{Tr}(X^*M_{n-1}Y)$. Suppose a matrix of unit Frobenius norm $C$ of rank two is stationary for $q_n/p$ on rank two at value $-h$, $h\ge0$. The conclusions below hold at every such matrix. A negative global minimum must be of rank two, since on a rank-one matrix $xy^*$ the form equals the expectation on $x\otimes y$ of the positive definite operator $\prod_i (I-F_i/2)$, where $F_i$ swaps the copies of site $i$.

## Filter identity

At a qutrit site choose any unit $u$, take $P=uu^*$, $R=I-P$, and extend each by identities. In a local orthonormal basis starting with $u$, let $C_{ij}$ be the blocks. Define
$$
 K=RCR,\quad D=C_{uu},\quad T=\operatorname{Tr}_{\rm site} C,\quad
 r=\|PC\|_F^2,\quad s=\|CP\|_F^2,\quad d=\|D\|_F^2 .
$$
Other blocks in the row and column of $u$ have the two costs
$$
 B=\sum_{v\perp u}(q'+hp)(C_{uv}),\qquad
 B'=\sum_{v\perp u}(q'+hp)(C_{vu}).
$$
Here each sum uses just the other two basis vectors. Then
$$
 \boxed{\quad q_n(K)+h(1-r-s)=\tfrac12 q'(D),\qquad B=B'.\quad}      \tag{1}
$$
There is an exact two-variable refinement. Put $E=\tfrac12 q'(D)+hd$. For arbitrary complex $z,w$,
$$
 (q_n+hp)((R+zP)C(R+wP)^*)=E|1-z\bar w|^2+B|z-w|^2.                \tag{2}
$$
Indeed the left side expands to
$$
 L+B|z|^2+B'|w|^2+E|zw|^2-\operatorname{Re}(z\bar w\,b'(T-D,D)),
 \qquad L=(q_n+hp)(K).
$$
Stationarity at $z=w=1$ in each complex variable gives $B=B'$ and $b'(T-D,D)=2(B+E)$. Vanishing there gives $L=E$. Now $p(K)=1-r-s+d$, proving (1) and (2). This argument works in any finite dimension. It uses no second-order hypothesis.

In particular
$$
       \sum_j(q'+hp)(C_{uj})=\sum_j(q'+hp)(C_{ju})
                     =\tfrac12 b'(T,D).                             \tag{3}
$$
Under lower-copy nonnegativity on rank at most two, (3) defines the same positive semidefinite Hermitian form on the local space from either family of slices. In the first two sums one may fix the $j$-basis independently of $u$, by unitary invariance of the sum.

## Joint spectral constraints

Take qutrit sites and assume nonnegativity one copy below. The matrix $K$ has $q_n(K)\ge0$ by the qubit decomposition in [adaptive-qubit.md](adaptive-qubit.md). Also $q'(D)\le d$, since $M_{n-1}$ has eigenvalues $(-1/2)^j$. Therefore
$$
                   h(1-r-s)\le d/2.                                \tag{4}
$$
Write $C=U S V^*$ with isometries $U,V$ and $S=\operatorname{diag}(a,b)$, $a\ge b>0$, $a^2+b^2=1$. Since
$PCP=(PC)V S^{-1} U^*(CP)$, $d\le rs/b^2$. Put $k=2hb^2$. We obtain
$$
 (r+k)(s+k)\ge k(1+k),\qquad
 \operatorname{Tr}_{\widehat i}(CC^*+C^*C)
        \succeq 2(\sqrt{k(1+k)}-k) I_3.                            \tag{5}
$$
Here $\widehat i$ means trace away all other sites. The second inequality follows by arithmetic-geometric mean for every $u$. This gives a joint lower bound of order $\sqrt h$ for $b$ bounded below, complementing the individual linear bounds in [projection-floor.md](projection-floor.md).

For unweighted planes put $x=\|PU\|_F^2,\ y=\|PV\|_F^2,\ \delta=x+y$. Since $r+s\le a^2\delta$ and $d\le a^2xy\le a^2\delta^2/4$, (4) gives
$$
 \lambda_{\min}\operatorname{Tr}_{\widehat i}(UU^*+VV^*)
       \ \ge\ 2(\sqrt{4h^2+2h/a^2}-2h).                            \tag{6}
$$
The left side is $D_i$ of [spin-neighborhood.md](spin-neighborhood.md). All these bounds apply site by site and simultaneously to every direction.

## Singular values and off-diagonal costs

Now take four qutrits. Let $\Delta(X)=(\sigma_1(X)-\sigma_2(X))^2$. By [the verified three-site bound](trace-bound.md) and the [adaptive estimate](adaptive-qubit.md), $q_4(K)\ge\Delta(K)/17$. In fact, in the adaptive basis $(v,w)$ of the retained plane that diagonalizes the balanced local density of $K$, the third axis in the proof of (7) there gives the stronger
$$
              q_4(K)\ge\frac{\Delta(K)+\Delta(C_{vw})+\Delta(C_{wv})}{17}.
                                                                    \tag{7}
$$
The two additional terms refer to that basis only. If $K=0$ all three terms vanish.

If $\delta\le1$, the larger singular value of $K$ is at least $a\sqrt{(1-x)(1-y)}\ge a\sqrt{1-\delta}$. Indeed $U^*RU\succeq(1-x)I$ and $V^*RV\succeq(1-y)I$, and the two outer factors of $K=(RU)S(RV)^*$ can be replaced by the positive square roots of these Grams using polar decomposition. The smaller singular value is at most $b$ by contraction. Thus
$$
 \boxed{\quad \frac{(a\sqrt{1-\delta}-b)_+^2}{17}
                +h(1-a^2\delta)\le \frac{a^2\delta^2}{8}.\quad}       \tag{8}
$$
In particular $1-b/a\le 1-\sqrt{1-\delta}+\sqrt{17/8}\,\delta$. The conclusion for the singular values is meaningful even at $h=0$. A small common omitted local level forces nearly equal singular values at any such stationary point.

Run `python -B check_joint.py` with NumPy and the companion check_adaptive.py. The controls check the general expansion, arbitrary nonstationary inputs with their derivative terms retained, and exact stationary families including spin zeros. These controls do not evaluate a hypothetical stationary negative. Only (7)–(8) require the quantitative three-site certificate. The qualitative lower-copy premise of (4)–(6) for four sites also follows from that certificate.
