# A sharp rank-two inequality on the NPT side of the qutrit PPT boundary

28 December 2026. **Research draft awaiting independent review.** This is an analytic extension of [sharp-ppt-margin.md](sharp-ppt-margin.md). It gives an explicit interval on the NPT side for **every** finite number of copies. Its width shrinks with the copy count. A sharp minimum is a stronger requirement than nonnegativity at a given parameter.

## 1. Theorem

Use $t=-\alpha$, and for a complex matrix $C$ of rank at most two on $n$ qutrits put
$$
 q_t(C)=\sum_{J\subseteq[n]}(-t)^{|J|}\|\operatorname{Tr}_J C\|_F^2,
 \quad p(C)=\|C\|_F^2,\quad l(C)=\|C\|_1^2,\quad
 G_t(C)=q_t(C)-(1-t)^{n-1}\big(p(C)-t\,l(C)\big).
$$
The 1-norm is the trace norm. Put $b=2/3$, $t_0=1/3$, and let $\mathcal E$ consist of products of a positive semidefinite matrix of rank at most two on one site and rank-one orthogonal projectors elsewhere, times an arbitrary phase. Include zero. Use Frobenius distance. For $n\ge2$,
$$
 \boxed{\displaystyle
     1/3\le t\le1/3+\frac1{3600\,n^2}
       \quad\Longrightarrow\quad
 G_t(C)\ \ge\ \tfrac12 G_{t_0}(C)\
          \ge\ \frac{b^n}{160 n}\operatorname{dist}(C,\mathcal E)^2 .}       \tag{1}
$$
In particular, at fixed singular values the exact minimum of $q_t$ on this interval is
$(1-t)^{n-1}(p-tl)$, with equality precisely on $\mathcal E$. On the unit Frobenius sphere it is $(1-2t)(1-t)^{n-1}$, requiring equal nonzero singular values. Elements of $\mathcal E$ give the stated values by direct multiplication. The lower bound $G_t\ge0$ below $1/3$ is in the preceding note. At one copy the trace inequality suffices throughout.

The parameter of (1) stays below $1/2$. In particular (1) is not a resolution of the unrestricted Werner endpoint. The interval concerns the [Mishra–Senthilkumar conjectured sharp curve](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1215-L1224). Its left endpoint in (1) gives the qutrit case of [Das, Bäuml and Horodecki, Conjecture S1](https://arxiv.org/pdf/2612.02372v1#page=24).

## 2. Distance to the minimizing products

Abbreviate $G=G_{t_0}(C)$. At any site choose **any** orthonormal basis and let $C_{ij}$ be its matrix blocks. Set $T=\sum_i C_{ii}$ and
$$
                   L=\left(\sum_i\|C_{ii}\|_F\right)^2-\|T\|_F^2 .
$$
We claim
$$
                             L\le 4 b^{-n}G .                           \tag{2}
$$
Indeed the proof of (11) of [sharp-ppt-margin.md](sharp-ppt-margin.md) bounds its slack from below by $L$, retaining the term $2\sqrt{p_{ii}p_{jj}}$ for each pair. At $d=3,\ t=1/3$, (12) in that proof therefore improves the second inequality of (4) there by $L/3$. Multiplication by $t_0$ in the transfer to $H_{t_0}$, then by $b^{n-2}$ for the other sites, gives $G\ge b^{n-2}L/9$. This proves (2).

For a fixed site let $D=T/\|T\|_F$ when $T\ne0$ and take any unit $D$ otherwise. Set $V_{ij}=\langle D,C_{ij}\rangle_F$, $H=(V+V^*)/2$, with inner product conjugate-linear in the first variable. Under a common basis change the same $H$ transforms by conjugation. In every basis $c_i=H_{ii}$ obeys $|c_i|\le a_i=\|C_{ii}\|_F$ and $\sum_i c_i=\|T\|_F$. Hence
$$
 \sum_i\|C_{ii}-c_i D\|_F^2=\sum_i(a_i^2-c_i^2)\le L,\qquad
 \sum_i(a_i^2-(c_i)_+^2)\le L .
$$
For the second inequality use $\sum_i(c_i)_+\ge\|T\|_F$ and compare the nonnegative cross terms. The Haar average of the first left side is $\|C-H\otimes D\|_F^2/4$, since the partial trace of the difference is zero. In general the average squared diagonal-block sum of $U$ is $(\|U\|_F^2+\|\operatorname{Tr}_{\rm site}U\|_F^2)/(d+1)$, by the second moment of a unit vector. In the eigenbasis of $H$ the second left side bounds $\|H_-\|_F^2$ from above. Here $H_-$ is the negative part. The discarded component $-H_-\otimes D$ is orthogonal for the real Frobenius inner product to $C-H\otimes D$, by the definition of $H$. Thus
$$
                \|C-H_+\otimes D\|_F^2\le 20 b^{-n}G .
$$
If $H_+\ne0$, project the local matrix factor onto its complex line. Otherwise choose any line through a nonzero positive matrix. In both cases the loss of squared norm is at most $20 b^{-n}G$. The projections at the $n$ sites commute, so projecting onto their product loses at most $20n b^{-n}G$. Call the result $Y_0$.

A best rank-two truncation $Y$ of $Y_0$ can be taken in $\mathcal E$. Indeed $Y_0$ is a scalar times a product of positive matrices. The two largest product eigenvalues can be chosen to differ in only one factor, also in the presence of ties. Since $C$ itself has rank at most two, the truncation error is at most $\|C-Y_0\|_F$. With $E=C-Y$ we get
$$
                 p(E)\le 80 n b^{-n}G,\qquad \operatorname{rank}E\le4.   \tag{3}
$$
This proves the distance estimate at $t_0$.

## 3. A separable remainder and the negative modes

Under matrix vectorization set $P=\Phi_3$, the orthogonal projection onto $I_3/\sqrt3$, and $Q=I-P$. Use a subscript set for tensor products on those sites and the identity on empty sets. With $\lambda=3t-1$, the form $q_t$ is the quadratic form of $(Q-\lambda P)^{\otimes n}$.

Fix a spectator site of $Y$, with local projector $L=ee^*$. Set
$$
 V=(L-I_3/3)/\sqrt b,\qquad S=|V\rangle\langle V|.
$$
Both $Q-S$ and $Q+S$ are separable across the row and column indices. To see the first assertion write $Q-S=D+Q_2$, with $D$ projecting onto the two off-diagonal blocks between $e$ and $e^\perp$, and $Q_2$ the traceless projection on the plane $e^\perp$. The first has a product basis and the second has the qubit resolution in §3 of the preceding note. For the other assertion take a uniform complex unit vector $u$ in the plane and set $x=(e+u)(e-u)^*/2$. This is a unit rank-one matrix and
$$
 \mathbb E |x\rangle\langle x|=\tfrac38 S+\tfrac18D+\tfrac1{24}Q_2.
$$
Indeed phase averaging removes the mixed terms between the two off-diagonal blocks and the diagonal blocks. Each off-diagonal block has squared norm $1/4$ and is isotropic in dimension two. The diagonal part has fixed component $\sqrt{3/8}\,V$ and centered component $-(uu^*-I_{e^\perp}/2)/2$, isotropic in the traceless space with mean squared norm $1/8$. Thus
$$
 Q+S=\tfrac{16}3\mathbb E|x\rangle\langle x|+\tfrac13D+\tfrac79 Q_2.
$$
On any spectator set $T$, $Q_T-S_T$ is separable as well. Expand each $Q$ and $S$ as half the sum and half the difference of $Q+S,Q-S$. Only terms with an odd number of minus choices survive, all with positive coefficients.

Let $J$ be any nonempty set of $k$ sites, $B=J^c$, and $T$ the spectators of $Y$ in $B$. If $Y=0$, choose the active site and the spectator directions arbitrarily. The positive projection $A=Q_B-S_T Q_{B\setminus T}$ is separable on $B$ and annihilates $Y$ since $QL=SL$ at every spectator. We get
$$
 p_J(E):=\langle E,P_J Q_B E\rangle
   \ \le\ 4\cdot2^{-k}\,[q_{t_0}(E)+b^{n-1}p(E)].                         \tag{4}
$$
Indeed for the part with $P_J A$, replace $E$ by $C$ and use a product resolution of $A$. Each resulting slice $K$ on $J$ has rank at most two. Thus
$$
 \langle K,P_J K\rangle=3^{-k}|\operatorname{Tr}K|^2
     \le 2\cdot3^{-k}p(K),\qquad
 \langle K,Q_J K\rangle\ge b^k p(K)/2
$$
by the preceding sharp margin. Summing gives at most $4\cdot2^{-k}\langle E,Q_J A E\rangle\le4\cdot2^{-k}q_{t_0}(E)$.
For the remaining part enlarge the projection to $P_J S_T I_{B\setminus T}$. Every unit vector in its range has largest squared Schmidt coefficient at most $3^{-k}b^{|T|}\le 2^{-k} b^{n-1}$, by the spectra of $I_3/\sqrt3,V$ and $|T|\ge n-k-1$. This also holds with the free active factor. Its squared overlap with $E$ is at most four times this bound times $p(E)$, by nuclear norm duality and (3). This proves (4) by taking the normalized projection of $E$ if nonzero.

## 4. Cancellation of the linear term

Multiply both $C$ and $Y$ by a common phase so that the active factor $Y_h$ of $Y$ is positive semidefinite. Write $w=\operatorname{Tr}Y_h$, $s=1-t,\ z=t/s$. For $w>0$ define $Z_t$ blockwise on the orthogonal decomposition of the spectator Hilbert space into choices of the lines $e$ and their orthogonal planes. On a block with $j$ planes let its action on the active site be
$$
 Z_t|_j=\begin{cases}
 I,&j=0,\\
 (-z)^j\left(I-Y_h/(tw)\right),& j\ge1.
 \end{cases}
$$
Use the identity on each spectator block. For $w=0$ use $Z_t=0$ throughout. For $t_0\le t\le1/2$ this is a contraction and $\langle Z_t,Y\rangle=w$. In fact at $j\ge1$ its eigenvalues interpolate between $(-z)^j$ and $(-z)^{j-1}$ according to the eigenvalues of $Y_h/w$. For any contraction $Z$ with $\langle Z,Y\rangle=w$ set
$$
 D_Z=l(C)-l(Y)-2w\operatorname{Re}\langle Z,E\rangle\ge0.
$$
The inequality follows from $\operatorname{Re}\langle Z,C\rangle\le\sqrt{l(C)}$. Since $(Q-\lambda P)^{\otimes n}Y=s^{n-1}(Y-twZ_t)$, expansion around $Y$ gives
$$
 G_t(C)=q_t(E)-s^{n-1}p(E)+t s^{n-1}D_{Z_t}.                             \tag{5}
$$
In particular $q_{t_0}(E)\le G+b^{n-1}p(E)\le(1+120n)G$.

For $0\le\lambda\le1/5$,
$$
 (1+\lambda)D_{Z_t}\ge(1-\lambda)D_{Z_{t_0}}.                           \tag{6}
$$
For $\lambda>0$, it suffices to show that $((1+\lambda)Z_t-(1-\lambda)Z_{t_0})/(2\lambda)$ is a contraction, since it agrees with $Y$ in the required pairing. Here $z=(1+\lambda)/(2-\lambda)\ge1/2$ and
$(1+\lambda)(1-z)-(1-\lambda)/2=\lambda(1-5\lambda)/(4-2\lambda)\ge0$.
Multiplying by the increasing geometric sums gives $(1+\lambda)(1-z^j)\ge(1-\lambda)(1-2^{-j})$ for each $j\ge1$. Hence
$0\le (1+\lambda)z^j-(1-\lambda)2^{-j}\le2\lambda$ for all $j\ge0$. This proves the claim for the signed powers at both ends of each interpolation. At $\lambda=0$ equality holds.

## 5. The interval

Expand $q_t(E)$ in the orthogonal $P,Q$ sectors. Using (3)–(5) and bounding all nonempty sectors in absolute value yields
$$
 q_t(E)\ge q_{t_0}(E)-
      (4+960n)\big((1+\lambda/2)^n-1\big)G .
$$
Put $\theta=(1-\lambda)(s/b)^{n-1}=(1-\lambda)(1-\lambda/2)^{n-1}$. Subtract $\theta G$ in (5). The $D_Z$ difference is nonnegative by (6), the extra $(1-\theta)q_{t_0}(E)$ is nonnegative, and the negative squared-norm difference is $-\lambda s^{n-1}p(E)\ge-120 n\lambda G$. Therefore
$$
 G_t(C)\ge\left[\theta-(4+960n)\big((1+\lambda/2)^n-1\big)
                     -120 n\lambda\right]G.
$$
For $0\le\lambda\le1/(1200 n^2)$ we have $\theta\ge1-n\lambda$ and
$(1+\lambda/2)^n-1\le (n\lambda/2)/(1-n\lambda/2)\le0.51 n\lambda$.
The total loss from 1 is at most $(123.04n+489.6n^2)/(1200n^2)<1/2$ for $n\ge2$, proving (1).


## 6. Replay

Run **python -B check_sharp_window.py** with assertions enabled and NumPy, keeping check_sharp_margin.py beside it. Separate from the proof, this checks rational endpoint values, a finite average for both plane identities, the construction of $Y$, every subset bound (4), and the cancellations and comparisons in (5)–(6). The 72 complex cases include rotated attaining products and perturbations on two to four qutrits. The largest numerical discrepancy or negative slack was below $2.25\cdot10^{-13}$ in check_sharp_window.log. The companion note and its own controls are included for the sharp input at $t_0$.
