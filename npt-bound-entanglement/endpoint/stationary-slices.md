# A spectral restriction and fourth-moment bounds at a first Werner zero

28 December 2026. This is an analytic necessary condition for a failure of the unrestricted endpoint. It also applies to higher copy counts under a lower-copy hypothesis.

## 1. Setting and result

Write
$$
 q_{k,t}(C)=\sum_{J\subseteq[k]}(-t)^{|J|}\|\operatorname{Tr}_J C\|_F^2
$$
and let $b_{k,t}$ be its polarization, conjugate-linear in the first slot. Assume $0<t\le1/2$ and $q_{k-1,t}\ge0$ at rank at most two. Suppose $C$ is a rank-two critical point of $q_{k,t}$ of value zero. It is enough that the first derivatives under all left and right filters at the chosen qutrit vanish.

Choose a distinguished site with blocks $C_{ij}=A_i B_j^*$ from a two-column factorization. Abbreviate the lower-copy forms by $q,b$, and use
$$
 Q_{ij,kl}=b(C_{ij},C_{kl}),\qquad
 h(x,y)=q\left(\sum_{ij}x_i\bar y_j C_{ij}\right),\qquad
 S=\operatorname{Tr}Q,\qquad s=1/t-2 .
$$
The matrix $Q$ is Hermitian, and $h(x,y)\ge0$ for all $x,y$. Thus $Q$ is block positive. It need not be positive semidefinite. Use $\Omega=\sum_i|ii\rangle$. The critical equations give
$$
             \mu=\operatorname{Tr}_2 Q=(\operatorname{Tr}_1 Q)^T,
             \qquad Q\Omega=(2+s)\operatorname{vec}\mu .           \tag{1}
$$
Here $\mu\succeq0$ has trace $S$. Indeed the recursion is $q_{k,t}(C)=\sum q(C_{ij})-tq(\sum C_{ii})$. Replace $C$ by $(I+\epsilon G)C$ at the chosen site for arbitrary $G$. In the derivative with respect to $\bar\epsilon$, the coefficient at $\bar G_{ij}$ says $\sum_l b(C_{jl},C_{il})=t\,b(C_{ji},\sum_l C_{ll})$. The right filter gives the other equality.

If $S=0$, then $h$ vanishes identically by averaging, so $Q=0$ by polarization. Otherwise write $p_1\ge p_2\ge p_3=r$ for the eigenvalues of $\mu/S$. Define
$$
                P=S^2-2\operatorname{Tr}(\mu^2),\qquad
                D=S^2-\operatorname{Tr}(Q^2).
$$

**Theorem.** These numbers necessarily satisfy
$$
 \boxed{\quad r\ge\frac{s}{1+2s},\qquad
       p_1\le\frac{6+2s}{11+10s+3s^2},\qquad
       p_1-p_2\le 2r,\quad}                                       \tag{2}
$$
$$
 \boxed{\qquad P\ \ge\ \tfrac{48}{55}\, r S^2,\qquad
           0\le D\le 2P-\tfrac3{11}s S^2 .\qquad}                 \tag{3}
$$
In particular, a small $P/S^2$ forces the spectrum close to $(1/2,1/2,0)$ with error linear in this ratio. At $s=0$ a nontrivial equality case of the upper bound on $D$ requires $r=0$. For four copies any critical zero at the endpoint with $S=0$ or $r=0$ at even one site is a spin wedge, by [slice-kernels.md, Section 2](slice-kernels.md). Indeed the zero row of the marginal gives an aligned zero of $h$.

For a negative four-copy example, the first zero on the path in $t$ must be in $[0.4979122768,1/2)$, by [the earlier bound](../draft.md) and continuity of minimization over the compact rank-at-most-two unit sphere. It is rank two by strict rank-one positivity. It is critical and the lower-copy hypothesis holds. At this first zero $S>0$ at every site, since for $t<1/2$ the lower-copy form on rank at most two dominates $(1-2t)^{k-1}$ times squared Frobenius norm by the expansion into endpoint and identity factors. Thus the floors in (2) and (3) are strictly positive there. These conditions do not assert the existence of a first zero.

## 2. Orthogonal directions

Normalize to $S=1$ until the end. Work in any common orthonormal basis. Write $m_i=\mu_{ii}$, $d_i=h(e_i,e_i)$, $h_{ij}=h(e_i,e_j)$ and $R_{ij}=\operatorname{Re} b(C_{ii},C_{jj})$. For distinct $i,j,k$ set
$$
       t_k=(h_{ij}+h_{ji})/2,\qquad T=\sum_l t_l,\qquad a_k=T-t_k .
$$
Symbols $t_k$ here denote slice quantities, distinct from the Werner parameter $t$. From the row and column sums and (1),
$$
 d_i=m_i-a_i,\qquad
 R_{ij}=(1+s)(1/2-m_k)+t_k .                                      \tag{4}
$$
In fact $R_{ij}+R_{ik}=(2+s)m_i-d_i$, a three-equation system with the indicated solution.

For any four labels $x,y,z,w$, denote $C_{xy}=\sum x_i\bar y_j C_{ij}$. Then
$$
 |b(C_{xy},C_{zw})|
 \le \sqrt{h(x,y)h(z,w)}+\sqrt{h(x,w)h(z,y)} .                       \tag{5}
$$
Average $h(x+\alpha u z,y+\beta u w)$ over fourth roots $u$, choosing the phase of $\alpha\bar\beta$ to subtract the absolute mixed term. Divide by $2|\alpha\beta|$ and minimize over product and ratio of magnitudes independently, taking limits for zeros. This proves (5).

Consequently $|R_{ij}|\le\sqrt{d_i d_j}+t_k$. By (4),
$$
                (1+s)m_i\le\sqrt{d_i}(\sqrt{d_j}+\sqrt{d_k}).       \tag{6}
$$
For the complement of $i$ let
$$
 r_i=d_j+d_k+4t_i-2R_{jk}=d_i-s(1-2m_i).
$$
This is twice the value on that complementary compression when the distinguished site alone uses the endpoint parameter. It is fixed under rotations in the complement. The upper bound on $R_{jk}$ gives
$$
           r_i\ge 2t_i+(\sqrt{d_j}-\sqrt{d_k})^2,\qquad
           (1+2s)m_i\ge s+T+t_i.                                 \tag{7}
$$
This proves the lower bound in (2).

Average $d_j+d_k$ over an orthonormal basis of the complementary two-plane. For a Haar unit vector $y$ there, the expectation of $(yy^*)^{\otimes2}$ is $(I+F)/6$. Thus the average is
$$
        (d_j+d_k+2t_i)-r_i/3
           =1-2m_i+d_i-r_i/3.
$$
Indeed the two contractions are the sum of the four block values in the square and the value on the sum of its two diagonal blocks. Squaring (6) and using the average gives
$$
       (1+s)^2m_i^2\le 2d_i\{(1+s/3)(1-2m_i)+2d_i/3\}.
$$
Both factors on the right are nonnegative, so one can increase $d_i$ to $m_i$. Solving gives the upper bound in (2).

## 3. Splitting of the two largest weights

Diagonalize $\mu$ in decreasing order. In the first two coordinates let
$$
       y=(e_1+u e_2)/\sqrt2,\qquad z=(e_1-u e_2)/\sqrt2
$$
with $u$ uniform on the fourth roots of unity. Then $C_{yz}+C_{zy}=C_{11}-C_{22}$ and
$$
          \mathbb E h(y,z)=\mathbb E h(z,y)=(r_3-2t_3)/4 .
$$
Indeed $2C_{yz}=C_{11}-C_{22}+u C_{21}-\bar u C_{12}$. Also $h(y,e_3)+h(z,e_3)=h(e_3,y)+h(e_3,z)=a_3$. Apply (5) to the two terms against $C_{33}$, use scalar Cauchy–Schwarz on their off-diagonal terms and average. By (4),
$$
 \begin{aligned}
  |(1+s)(p_1-p_2)+t_2-t_1|
       &=|R_{13}-R_{23}|\\
       &\le\sqrt{d_3(r_3-2t_3)}+a_3\\
       &\le r-\tfrac12 s(1-2r)-t_3 .
 \end{aligned}                                                     \tag{8}
$$
As $r\le1/3$, this implies $\Delta=p_1-p_2\le r+|t_1-t_2|\le2r$ by (7), and $T+t_3\le r$.

For the first part of (3), $P=2r-3r^2-\Delta^2$. Use $\Delta\le2r$ up to $1/11$, then $\Delta\le r+1/11$ up to $5/22$ by $p_1\le6/11$, then $\Delta\le1-3r$ by ordering. For $r>0$ these give respective lower bounds on $P/r$ of
$$
     2-7r,\qquad 20/11-4r-1/(121r),\qquad 8-12r-1/r .
$$
Each is concave and the endpoint minima are all at least $48/55$. At $r=0$ use $\Delta=0$.

## 4. A norm comparison

The conditional matrix $K(x)$ defined by $h(x,y)=y^*K(x)y$ is PSD. Average $(\operatorname{Tr}K(x))^2-\operatorname{Tr}(K(x)^2)$ over a standard complex Gaussian $x$. The result is $D$ by [the fourth-moment identity](slice-kernels.md), since the two marginals have equal squared norm. This proves $D\ge0$.

Use only the diagonal of $Q$ and the entries $R_{ij}$ in bounding its squared norm from below. Opposite off-diagonal block values have squares summing to at least $2t_k^2$. Consequently
$$
 \|Q\|_F^2\ge\sum_i \left[(p_i-T+t_i)^2
             +2\big((1+s)(1/2-p_i)+t_i\big)^2+2t_i^2\right].
$$
Replacing $s$ on the right by zero decreases it by at least $3s/11$. Indeed $\sum(1/2-p_i)^2=\sum p_i^2-1/4\ge1/12$, and $\sum(1/2-p_i)t_i\ge-T/22\ge-1/66$. Expanding at zero yields
$$
           D\le \tfrac32 P+2p\cdot t-T^2-5\sum_i t_i^2-3s/11,      \tag{9}
$$
where $p\cdot t=\sum p_i t_i$. We show that the three middle terms together are at most $P/2$.

For $r\ge1/8$, $p_1\le6/11$ gives
$$
     \sum p_i^2 \le (6/11)^2+(1-6/11-1/8)^2+(1/8)^2<7/16 .
$$
The triple on the right majorizes the one on the left by the largest and smallest component bounds. Maximizing the quadratic in the three $t_i$'s even without constraints gives $(\sum p_i^2-1/8)/5<P/2$, by inverting $5I+\mathbf1\mathbf1^T$.

For $0\le r\le1/8$ put $k_0=t_3,\ u=|t_1-t_2|$. Use $\Delta\le r+u-k_0$ from (8) and $2p\cdot t\le(1-r)T+(3r-1)k_0+\Delta u$. Then
$$
 \begin{aligned}
 P/2-2p\cdot t+T^2+5\sum_i t_i^2
   \ \ge\ &r-T+rT+\tfrac72T^2-3r^2+(u-r)^2\\
            &+k_0(1-2r-5T+2u)+7 k_0^2 .
 \end{aligned}
$$
The coefficient of $k_0$ is nonnegative since $T\le r$. The first five terms decrease as a function of $T\in[0,r]$, because $-1+r+7T\le0$. At $T=r$ they sum to $3r^2/2$. This proves (3) and strictness of the upper bound for $r>0$, on restoring scale.

## 5. Replay and scope

Run `python -B check_stationary_slices.py` with NumPy and check_slice_kernels.py. This verifies the endpoint fractions with rational arithmetic and tests the two quadratic expansions in Section 4 at 256 rational inputs. It checks (1) through (8) on 128 physical spin-wedge cases using direct traces, including random complex local bases. The largest of the stationary residuals and the absolute values of $P/S^2,D/S^2$ on nonzero slices was below $4\cdot10^{-15}$.

An abstract control at $0\le s<1$ is $Q=((1-s)I+(5+3s)|\Omega\rangle\langle\Omega|)/24$. It has $S=1,\ \mu=I/3$ and satisfies (1). Seven choices of $s$ are included. There is no assertion that these matrices arise from physical rank-two inputs. They show why an argument using only single-site block positivity and (1) cannot rule out every first zero. The output is in check_stationary_slices.log.
