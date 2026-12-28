# A fixed NPT interval with the exact minimum for every number of qutrits

28 December 2026. **Research draft awaiting independent review.** Analytic implication from an all-copy NPT Werner input in dimension three. The exact example uses [Faisal, arXiv:2611.34921v2, Theorem 2(c)](https://arxiv.org/pdf/2611.34921v2#page=3) as an external theorem. Its computer certificate is not independently audited here. The new argument uses no finite-copy endpoint certificate.

## 1. Statement

Let $C$ be any complex matrix of rank at most two on $(\mathbb C^3)^{\otimes n}$, $n\ge1$. Write $p(C)=\|C\|_F^2,\ l(C)=\|C\|_1^2$ with the nuclear 1-norm. For $t=-\alpha,\ z=t/(1-t)$ define
$$
 q_t(C)=\sum_{J\subseteq[n]}(-t)^{|J|}\|\operatorname{Tr}_J C\|_F^2,\quad
 Q_z(C)=\frac{q_t(C)}{(1-t)^n},\quad
 G_z(C)=Q_z(C)-(1+z)p(C)+zl(C).
$$
These gaps are normalized, unlike the gaps in [sharp-npt-window.md](sharp-npt-window.md). Put $r=1/2$, corresponding to $t_0=1/3$. Then
$$
 \boxed{\displaystyle
       r\le z\le r+10^{-9}
        \quad\Longrightarrow\quad
 G_z(C)\ge\tfrac12G_r(C)
          \ge\frac1{16480}\operatorname{dist}(C,\mathcal E)^2 .}         \tag{1}
$$
Here $\mathcal E$ consists of phase multiples of a positive semidefinite matrix of rank at most two on one site times rank-one orthogonal projectors on the other sites, including zero. Distance is Frobenius. The width in (1) is **independent of $n$**. In particular at every fixed singular spectrum,
$$
 \boxed{\displaystyle
  1/3\le t\le\frac{500000001}{1500000001}
      \quad\Longrightarrow\quad
 \min q_t=(1-t)^{n-1}(p-tl) .}                                         \tag{2}
$$
The equality cases are precisely $\mathcal E$ at that spectrum. On the unit Frobenius sphere the minimum is $(1-t)^{n-1}(1-2t)$, requiring equal singular values. For $0\le t\le1/3$ the same minimum is proved in [sharp-ppt-margin.md](sharp-ppt-margin.md).

The result extends the [Mishra–Senthilkumar proposed sharp formula, §9](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1215-L1224) to a fixed interval above the PPT boundary. The interval is small. It lies inside the established undistillability range used as input. This does not decide the all-copy endpoint $t=1/2$, which corresponds to $z=1$.

## 2. Separating the part that acts on the minimizing products

Write $F$ for swap, $D=\sum_i|ii\rangle\langle ii|$ in a local basis to be chosen, and $O=I-D$. The physical Werner operator is $S_z=I+z(I-F)$; partial transposition on the second party converts $S_z^{\otimes n}$ to the quadratic form $Q_z$ in the convention $\operatorname{vec}(uv^*)=u\otimes\bar v$.

Take a closest $Y\in\mathcal E$ and set $E=C-Y,\ g=G_r(C)$. Such a choice exists by compactness of the unit directions. By [uniform-stability.md, (1)](uniform-stability.md),
$$
                         p(E)\le8240g,\qquad\operatorname{rank}E\le4.   \tag{3}
$$
Rotate local bases so that the factors of $Y$ are diagonal, and remove a common phase from $C,Y$. These operations preserve the forms in (1). When $Y=0$, choose bases arbitrarily.

Split the physical operator in this basis using
$$
       B=\tfrac34 O,\qquad A_z=S_z-B,\qquad T_z=A_z-B=S_z-\tfrac32 O .
$$
Define
$$
 R_z(X)=\langle\operatorname{vec}X,(T_z^{\otimes n})^\Gamma
                                      \operatorname{vec}X\rangle,\qquad
 L_z(X)=Q_z(X)-R_z(X).
$$
Since $O^\Gamma=O$ annihilates every vectorized diagonal matrix, the operator for $L_z$ annihilates $Y$ exactly. Thus $L_z(E)=L_z(C)$. In particular, even though $E$ can have rank four, the full rank-two comparison in the next step can be applied to this term.

Let
$$
                    P=2D+O-(F-D).
$$
This is separable. For each unordered pair $i,j$, average the unnormalized product projector of $(e_i+\omega e_j)\otimes(e_i-\omega e_j)$ over the four fourth roots of unity. The result consists of the two diagonal projectors and the projector of $|ij\rangle-|ji\rangle$. Summing the three pairs gives $P$. The exact identity
$$
                      A_z=\tfrac38 P+\tfrac14 S_{4z-3/2}               \tag{4}
$$
is verified on the diagonal and on each pair of the two distinct indices.

## 3. Comparison independent of the number of sites

Assume a qutrit Werner source at $1/3<T\le1/2$ undistillable at all copy counts. Set $Z=T/(1-T),\ \rho=(3T-1)/(3-T),\ \gamma=Z(1/\rho-1)$, and write $\delta=z-r\ge0$. If $4\delta<Z-r$, set
$$
             \lambda=\left(1-\frac{4\delta}{Z-r}\right)^\gamma .
$$
Then
$$
                       L_z(C)\ge\lambda L_r(C)\ge0.                    \tag{5}
$$
Indeed the physical operator difference for $L_z$ is
$$
 (A_z+B)^{\otimes n}-(A_z-B)^{\otimes n}
            =2\sum_{|J|\ {\rm odd}} B_J (A_z)_{J^c},
$$
with products over the indicated sites. Expand each $A_z$ by (4). The sites with $P$ and $B$ are separable and identical for both parameters. Resolve them into positive sums of rank-one product projectors. Each remaining slice has rank at most two. On it apply [cycle-margin.md, (3)](cycle-margin.md) with parameters $r$ and $r+4\delta$. The factor is exactly $\lambda$, also valid with zero remaining sites since $\lambda\le1$. This proves (5) and uses no estimate multiplying a per-site loss.

For $r\le z\le 51/100$, the physical $T_z$ has eigenvalue one on every $|ii\rangle$ and eigenvalues $-1/2,\ 2z-1/2$ on the symmetric and antisymmetric combinations of distinct indices. Its eigenbasis is constant. Hence
$$
 \|T_z^{\otimes n}\|_{\rm op}\le1,\qquad
 \|T_z^{\otimes n}-T_r^{\otimes n}\|_{\rm op}\le4\delta.
$$
Indeed the derivative of any eigenvalue with $j\ge1$ variable factors has magnitude at most $2j(13/25)^{j-1}\le4$, by comparing consecutive terms. For any matrix $X$, the partial transpose of the projector of $\operatorname{vec}X$ has trace norm $l(X)$. Its eigenvalues are the squared singular values and the signed pair products. By trace duality and (3),
$$
             |R_r(E)|\le4p(E),\qquad R_z(E)\ge R_r(E)-16\delta p(E).    \tag{6}
$$
This estimate is made before partial transposition of the physical operator. Its constant would not follow by bounding the norm of the transposed tensor power.

## 4. Linear cancellation and constants

For clarity, here is the normalized version of [sharp-npt-window.md, (5)–(6)](sharp-npt-window.md). Let $w=\|Y\|_1$, with $Y_h$ the positive factor at the active site. On a spectator block where $j$ positions are orthogonal to the chosen rank-one lines, let $V_z$ have active factor $I$ for $j=0$ and
$$
                   (-z)^j (I-Y_h/(tw))\qquad(j\ge1),
$$
and the identity on that spectator block. For $w=0$ put $V_z=0$ instead. Set $D_z=l(C)-l(Y)-2w\operatorname{Re}\langle V_z,E\rangle$. These are nonnegative since $V_z$ is a contraction pairing to $w$ on $Y$. In fact its eigenvalues for $j\ge1$ interpolate between $(-z)^j$ and $(-z)^{j-1}$. The normalized quadratic operator applied to $Y$ is $(1+z)Y-zwV_z$. Thus
$$
           G_z(C)=Q_z(E)-(1+z)p(E)+zD_z,\qquad
                       zD_z\ge (r-\delta/3)D_r.                       \tag{7}
$$
For the second assertion, in (6) of the cited note substitute $\mu=3t-1=(2z-1)/(1+z)$ for its parameter denoted there by $\lambda$. We have $0\le\mu\le1/5$ here and $z(1-\mu)/(1+\mu)=(2-z)/3=r-\delta/3$. This part works at one site too.

The quadratic form $Q_r$ is positive semidefinite. At $z=r$, (7) gives
$$
             Q_r(E)\le g+\tfrac32 p(E),\quad
              D_r\le 2g+3p(E),\quad
              L_r(C)=L_r(E)\le g+\tfrac{11}2p(E)\le45321g,
$$
where the last inequality uses (6). Now (5)–(7) give
$$
 \begin{aligned}
 G_z(C)
 &\ge g-(1-\lambda)L_r(C)-17\delta p(E)-(\delta/3)D_r\\
 &\ge \left[1-45321(1-\lambda)-(18\cdot8240+2/3)\delta\right]g .      \tag{8}
 \end{aligned}
$$
In particular **any** all-copy qutrit Werner input $T>1/3$ supplies a nonzero fixed interval by this argument.

Use $T=543/1579,\ Z=543/1036,\ \rho=25/2097,\ \gamma=1086/25$ from the stated external premise. Bernoulli's inequality gives $1-\lambda\le 4\gamma\delta/(Z-r)=(4500384/625)\delta$. Thus the total loss from one in (8) is at most
$$
                    \frac{612163811042}{1875}\,\delta<1/2
                 \qquad (0\le\delta\le10^{-9}).
$$
The requirements $4\delta< Z-r,\ z\le51/100$ are satisfied. This proves (1). Equality in the minimum formula follows from (1) and (3) in one direction, and direct multiplication on $\mathcal E$ in the other.


## 5. Reproducibility and dependencies

Run **python -B check_fixed_interval.py** with assertions enabled and NumPy. The script checks the scalar constants, 324 rational local entries and 72 numerical examples at four parameters. It tests the split, its vanishing action on $Y$, the physical-norm estimate, linear cancellation, and the intervening inequalities. The maximum numerical discrepancy or negative slack in check_fixed_interval.log is below $1.74\cdot10^{-14}$. These controls do not replace the proof.

The accompanying package includes the analytic dependencies and their replay scripts. Read sharp-ppt-margin.md, sharp-npt-window.md, uniform-stability.md for (3) and (7), and grouped-margin.md, cycle-margin.md for (5). No previous four-copy certificate, automated conjecture search or verification of the external input is needed to check the analytic implication from an all-copy source at $T>1/3$.
