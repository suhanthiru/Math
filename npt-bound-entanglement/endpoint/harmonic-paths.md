# A growing range of spherical-harmonic tests for the Werner endpoint

28 December 2026. This note gives a lower bound for the spectral test in [Mishra and Senthilkumar, Proposition H](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/whole-problem-routes/README.md#L108-L131), pinned file blob 4adb467a5e4c207d17018d4d526cbe22175c3cfe. Here $N$ counts qutrit sites and $m$ is a harmonic degree, equivalently an auxiliary replica count.

**Result.** For every $N$ the spectral test is nonnegative through every $m\le (3/5)(1.86)^N$. For $N\ge52$ this extends through $m\le(1.86)^N$. Section 2 gives a purely analytic bound growing as $(5/3)^N$. Sections 3–5 obtain the faster rate using exact integer checks on at most seven qutrits. Section 5 gives the rule for each finite $N$.

| $N$ | 5 | 6 | 7 | 8 | 9 | 10 | 12 | 15 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Guaranteed through degree | 26 | 31 | 53 | 91 | 162 | 313 | 1160 | 8089 | 198986 |

The prior individual pair estimate gives degree 26 uniformly. The tests here concern every tensor in a harmonic space. A bound through finitely many degrees at each $N$ does **not** prove the endpoint at those $N$. The main limitation is quantified in §6.

## 1. The operator

Identify degree $m$ harmonic tensors on $V=(\mathbb R^3)^{\otimes N}$ with the symmetric tensors on $m$ copies of $V$ whose contraction on any two copies vanishes. We can complexify. Write $F$ for swap, $\Phi=|\Omega\rangle\langle\Omega|$, $\Omega=\sum_{i=1}^3|ii\rangle$, and put
$$
 P=\Phi/3,\quad Q=(2\Phi-I)/5=P-(I-P)/5,\quad T=|Q|=P+(I-P)/5.
$$
For two different replica indices $a,b$, a hat denotes a product on their $N$ sites. Thus $\widehat Q_{ab}=Q_{ab}^{\otimes N}$ and $\widehat P_{ab}$ annihilates harmonic tensors. The operator of interest is
$$
 \mathcal A_N=m[(5/2)^N-(1/2)^N]I+
 2\sum_{a<b}\left[(F_{ab}-I/2)^{\otimes N}-(5/2)^N\widehat Q_{ab}\right].       \tag{1}
$$
For clarity, this is the sum over subsets $S$ of $(-1/2)^{|S|}$ times the rotation Casimir on the sites outside $S$. On $m$ replicas the latter is $m(3^{N-|S|}-1)I+2\sum_{a<b}(F_{ab,S^c}-\Phi_{ab,S^c})$, by squaring the sum of the elementary skew generators over replicas. The sum over $S$ gives (1). The corresponding energy integrand on the unit sphere at $x$ with derivative $y$ is $q_N(xy^\top-yx^\top)/2$, as follows by squaring each entry of each partial trace. This is the link to the real skew version of the problem.

On symmetric tensors every two-replica swap has eigenvalue $+1$. The simultaneous eigenspaces of its local swaps in that sector have an even number of minus signs. Hence $(F_{ab}-I/2)^{\otimes N}$ has lower bound $2^{-N}I$ there. For $m\ge2$ it suffices to bound the quadratic form on harmonic tensors, for each fixed $a$,
$$
                       \sum_{b\ne a}\widehat Q_{ab}\ \le\ 1+(m-2)5^{-N}.       \tag{2}
$$
We omit $a$ when writing a star of operators indexed by $b$. Neither the summands nor their sum need preserve the harmonic space. For $m=1$ (1) is positive directly.

## 2. The even sector

The positive spectral part of $\widehat Q_b$, with the eigenspace $\widehat P_b$ removed, is $H_b=\widehat T_b E'_b$. Here $Z=2P-I,\ E_b=(I+\widehat Z_b)/2,\ E'_b=E_b-\widehat P_b$. Hence $H_b$ dominates the form on harmonic inputs and $\|H_b\|\le1/25$. It follows at once that the left side of (2) is at most $(m-1)/25$, the prior bound.

For distinct $b,c$, let $S$ swap the leaves $b,c$ at one site. Set $L=T_b^{1/2} S T_b^{1/2}$. On the local range of $P_b$, compression of $S$ is $I/3$, by contracting the two normalized entangled vectors. Thus this range and its image by $S$ give orthogonal two-dimensional blocks in which
$$
 S=\begin{pmatrix}1/3&\sqrt8/3\\ \sqrt8/3&-1/3\end{pmatrix},
 \quad T_b=\operatorname{diag}(1,1/5),\quad Z_b=\operatorname{diag}(1,-1).
$$
Indeed for an orthonormal basis $v$ of the range use $(S v-v/3)/\sqrt{8/9}$ as the second vectors. The orthogonal complement is $S$-invariant with $T_b=I/5$. On the displayed blocks $L$ has eigenvalues $3/5,-1/3$. Therefore $D=|L|/(3/5)$ has norm one. On those blocks $D=(2/7)L/(3/5)+(5/7)I$ and $D^{1/2}Z_b D^{1/2}$ has trace $4/21$ and determinant $-5/9$. Its norm is less than $17/20$, also on the complement where the norm is $1/3$.

Right multiplication by the swap of the two entire leaves and the identity $E'_b\le E_b$ give
$$
\begin{split}
 \|\sqrt{H_b}\sqrt{H_c}\|
 &=\|E'_b\widehat L E'_b\|
 \le (3/5)^N\|E_b\widehat D E_b\|\\
 &=(3/5)^N\|\widehat D^{1/2}E_b\widehat D^{1/2}\|
 \le h_N:=\tfrac12(3/5)^N(1+(17/20)^N).
\end{split}
$$
We used $-|L|^{\otimes N}\le\widehat L\le |L|^{\otimes N}$ and expanded $E_b$. Now $\|\sum_b H_b\|$ is the norm of the block Gram matrix with entries $\sqrt{H_b}\sqrt{H_c}$, by taking the row of all square roots. Its norm is at most the maximum row sum of block norms by symmetry. This gives (2) whenever
$$
                       (m-2)(h_N-5^{-N})\le24/25 .                           \tag{3}
$$

## 3. A signed calculation along paths

The following argument keeps the negative signs in $Q$. Set
$$
  G_b=\widehat Q_b+\tfrac{25}{24}\widehat Q_b^{\,2},
  \qquad B_b(s)=sG_b(I+sG_b)^{-1},\quad 0\le s\le1 .
$$
All inverses exist since the least eigenvalue of $\widehat Q_b$ is at least $-1/5$. For an eigenvalue $q\ne1$ we have $q\le 1/25$, so
$$
       g=q+\tfrac{25}{24}q^2\ge q+q^2/(1-q)=q/(1-q),\qquad
                           g/(1+g)\ge q .
$$
At $q=1$ no such comparison is needed, since $\widehat P_b$ annihilates harmonic tensors. It therefore suffices to prove $I-\sum_b B_b(1)\succ0$ on the entire replica space.

Write $G_b=\widehat T_b^{1/2}D_b\widehat T_b^{1/2}$, with $\|D_b\|\le K=49/24$, by taking the quotient by $|q|$. Define the operator matrix
$$
 \mathcal M_{bc}=\widehat T_b^{1/2}\widehat T_c^{1/2} D_c\quad(b\ne c),
 \qquad \mathcal M_{bb}=0 .
$$
If some power of $\mathcal M$ has norm strictly below one in the maximum of the component Hilbert norms, the required positivity follows. Indeed a first singularity at $s>0$ would give $x=\sum_b w_b\ne0$ with $w_b=B_b(s)x$, hence
$$
 w_b=sG_b\sum_{c\ne b}w_c,\qquad
 v_b=\widehat T_b^{1/2}\sum_{c\ne b}w_c,\qquad
 v=s\mathcal M v .
$$
This vector $v$ is nonzero since $w_b=s\widehat T_b^{1/2}D_bv_b$. The assumed power bound contradicts the last equation. At $s=0$ the operator in question is the identity.

A path of $k$ steps from $b_0$ through $b_1,\dots,b_k$, with consecutive indices different, contributes the product
$$
 \widehat T_{b_0}^{1/2}G_{b_1}\cdots G_{b_{k-1}}\widehat T_{b_k}^{1/2}D_{b_k}.   \tag{4}
$$
If all indices are distinct, expand the internal $G$'s. Each term before the final $D$ is a tensor power with local operator
$$
            T_1^{1/2} Q_2^{p_1}\cdots Q_k^{p_{k-1}} T_{k+1}^{1/2},
                          \qquad p_j\in\{1,2\}.                              \tag{5}
$$
The center is a common extra factor, indexed by zero. The following upper bounds on the operator norm of (5) are verified in §4.

| $k$ | $u_k$, all $p_j=1$ | $v_k$, at least one $p_j=2$ |
|---|---:|---:|
| 1 | .6000 | unused |
| 2 | .3233 | .2914 |
| 3 | .1732 | .1344 |
| 4 | .0867 | .0771 |
| 5 | .0443 | .0382 |

Thus (4) has norm at most
$$
                 C_k=K\{u_k^N+(K^{k-1}-1)v_k^N\}.                           \tag{6}
$$
For any subdivision of the path into pieces with distinct vertices within each piece, the product of the corresponding $C_j$'s is also valid. Pieces share their endpoint and starting point. This uses the exact product of matrix blocks, so it does not insert any extra commutation into (4).

## 4. Verification of the small norms

Run **python -B check_harmonic.py** with NumPy, python-flint and assertions enabled. The record is check_harmonic.log. In a product basis, group vectors by the three counts of colors among the $k+1$ leaves minus their respective counts at the center. Replacing an equal center-leaf pair with a different equal pair preserves this triple. This proves the block decomposition used for all the $\Phi_j$'s, with only sorted triples needed by color symmetry. Reversal of the list of internal exponents leaves the norm unchanged by adjunction and relabeling.

Write $M=\prod_{j=1}^{k-1}(2\Phi_{j+1}-I)^{p_j}$ in the displayed order in (5), and let $r/10000$ be the proposed upper bound. The required integer test is
$$
 5r^2\,25^{\sum p_j}(15I-4\Phi_{k+1})
            -10^8 M^\top(3I+4\Phi_1)M\succeq0 .                            \tag{7}
$$
This follows by congruence with $T_{k+1}^{-1/2}$, using $T=(3I+4\Phi)/15$ and $T^{-1}=(15I-4\Phi)/3$. For $k=1$ this is also the sharp norm calculation of §2. The code tests it by nonnegativity of all coefficients of $\det(tI+A)$ for the left side $A$ of (7), excluding a positive real root. For larger $k$ a numerical Cholesky factor is used only to suggest an integer matrix $B$. The checker forms $BAB^\top$ over the integers and checks strict diagonal dominance with positive diagonal in every row. This proves positive definiteness and forces the square matrix $B$ to be invertible. In all, 161 block tests were made, the largest of order 210.

## 5. Summation and degrees

The checker bounds the norm of $\mathcal M^k$ in the maximum component norm by summing operator norms along paths from a fixed leaf. Its routine **types** indexes a path by replacing each new leaf with the next unused integer, starting at zero. Adjacent labels differ. If the maximum label is $j$, the number of paths from the fixed initial leaf with this pattern is
$$
             (m-2)_j=(m-2)(m-3)\cdots(m-1-j).
$$
Indeed there are $m-1$ leaves in all. For each such pattern compute $d_0=1$ and
$$
  d_l=\min\{d_i C_{l-i}:0\le i<l,\ b_i,\ldots,b_l
                              \text{ pairwise distinct}\}.
$$
This is a valid bound by the last observation of §3. The resulting sufficient test is
$$
                     \sum_{\rm patterns}(m-2)_j d_k<1 .                      \tag{8}
$$
For each $k=1,\dots,5$ it is nondecreasing on integer $m\ge2$, so the upper limits are found by rational comparisons and bisection. Take the largest degree given by any of these tests, (3), and the individual pair estimate. These are lower bounds on the range of degrees that pass.

For an all-$N$ statement put $x=93/50$. At $m\le x^N$ the $k=5$ paths with distinct leaves cost at most $x^{5N} C_5$. For the others there is a repeated pair among at most ten nonconsecutive choices of positions. Each such choice leaves at most four free labels beyond the initial label. Use the single-step estimate $C_1^5$ for each path. The sum is at most
$$
 K\{(.0443 x^5)^N+(K^4-1)(.0382 x^5)^N\}
                +10 K^5\{(.6)^5x^4\}^N.
$$
All bases are below one, and this bound is below one at $N=94$ by rational comparison. For $N=1,\dots,93$ the checker tests the stated floors directly by (8), (3) or the degree 26 bound. This proves both assertions at the beginning.

## 6. What remains

Let $u,v$ be real orthonormal vectors, $J=uv^\top-vu^\top$ and $z=(u+i v)/\sqrt2$. Since $z^\top z=0$, $z^{\otimes m}$ is harmonic. On this tensor,
$$
 \langle\mathcal A_N\rangle=m[(5/2)^N-(1/2)^N]+m(m-1) q_N(J)/2 .             \tag{9}
$$
In fact the first pair expectation in (1) is $q_N(zz^*)$ by the global swap. The second, including its scalar, is the polarization of $q_N$ at $zz^*,\bar z z^\top$, by partial transpose. Their difference is $q_N(J)/2$ since $zz^*-\bar z z^\top=-iJ$ and the polarization is real there.

Thus to obtain a vanishing error on $q_N(J)$ by just substituting this tensor, it would suffice to have certified $m/(5/2)^N\to\infty$ along an unbounded sequence. A fixed negative skew example would persist on that sequence by padding both vectors with the same real three-letter GHZ vector of length $r$. Its rank-one projector has $q_r=((1/2)^r+2(1+(-1/2)^r))/3$, bounded away from zero. See the [pinned real skew reduction](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/whole-problem-routes/README.md#L91-L106) for the role of these tests in the unrestricted problem. The growth established here is slower than $(5/2)^N$, so (9) alone does not exclude such an example. No numerical search over physical witnesses is part of this proof.


The [independent cutoff check](audit_harmonic.py) enumerates all 16 subdivisions of each of 52 five-step path patterns. It checks the sufficient test at the displayed degrees for 10 and 20 sites and at the next degree. Failure of the sufficient test leaves the sign undecided.
