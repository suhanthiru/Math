# Four-copy positivity from a factor shared by two local rows

28 December 2026. At the endpoint $\alpha=-1/2$, let
$$
 M_k=(\mathrm{id}-\tfrac12\operatorname{Tr}(\cdot) I)^{\otimes k},
 \quad q_k(C)=\langle C,M_k(C)\rangle_F,\quad b_k(C,D)=\langle C,M_k(D)\rangle_F.
$$
All four sites below are qutrits. The proof uses [three-copy positivity](../verification.md), the analytic unitary choice in [one-site.md](one-site.md) and, for equality, the [three-copy zero classification](zeros-three.md) and [local positivity near spin wedges](spin-neighborhood.md).

## 1. Theorem

Factor $C=AB^*$ with both matrices of column rank two. Distinguish any one site. In some common orthonormal basis there write the rows as two-column arrays $A_i,B_i$ for $i=0,1,2$, with the two columns regarded as a single auxiliary label. Suppose on some nonempty subset $J$ of the three remaining sites there is a fixed two-column array $P$ such that, up to ordering tensor factors,
$$
             B_1=P\otimes z_1,\qquad B_2=P\otimes z_2.              \tag{1}
$$
The $z_i$ are arbitrary vectors on the complementary sites $I$. The condition also works on the $A$ side. It is intrinsic to that plane since changing its column basis acts only on $P$. There is no condition on $B_0$ or any of the $A_i$. In particular the array $P$ need not be supported on qubits.

**Theorem 1.** Under (1),
$$
    2 q_4(C)\ \ge\ \sum_{j=1,2}
          \big(q_3(A_jB_0^*)+q_3(A_0B_j^*)\big)\ \ge\ 0.           \tag{2}
$$
Every zero of $q_4$ here is a spin wedge, in the sense of (1) in [spin-neighborhood.md](spin-neighborhood.md). Formula (1) of the present note allows both planes to have full local support at all four sites, and every vector in each plane to be entangled at every one-site cut.

**Corollary 2.** In [slice-kernels.md](slice-kernels.md), a **single** projective direction $x$ with $\dim\ker K(x)\ge2$ suffices for nonnegativity and the same equality conclusion. The roles of $K,L$ may be reversed. Consequently, at every site of a hypothetical negative witness or a non-spin zero, every nonzero direction gives a conditional matrix of rank at least two.

## 2. A spectral observation with an additional register

Write $P_m=(I-F/2)^{\otimes m}$ where $F$ is a swap. For $0\le m\le2$ and any extra register $E$ use the positive metric
$$
             G=I_E\otimes P_m
$$
on $(E\otimes H_m)\otimes H_m$, where $H_m=(\mathbb C^3)^{\otimes m}$. Allow $H_0=\mathbb C$. For lists $y_i\in E\otimes H_m,\ z_j\in H_m$ define
$$
               N_{ij,kl}=\langle y_i\otimes z_j,G(y_k\otimes z_l)\rangle ,
               \quad 1\le i,j,k,l\le2.
$$
Put $T=N^\Gamma$ with partial transpose on the second label, $d_i=N_{ii,ii}$, $a=\operatorname{Tr}N$ and $c=\langle\Omega_2,T\Omega_2\rangle$ with $\Omega_2=|11\rangle+|22\rangle$.

**Lemma 3.** A common unitary change on the two lists, preserving $a,c$, can achieve
$$
                         (\sqrt{d_1}+\sqrt{d_2})^2\le 2a-c.       \tag{3}
$$
If a list is dependent, annihilate one column. Then $c$ equals the single surviving diagonal value and (3) follows. For independent lists first choose orthonormal column frames $U,V$ of their spans and use subscript 0 for that compression. We have
$$
                N_0\succeq 2^{-m} I,\qquad \|T_0\|_{\rm op}\le1.
$$
The second assertion holds since $T_0$ is the compression by $U\otimes\bar V$ of $I_E\otimes (I-|\Omega_3\rangle\langle\Omega_3|/2)^{\otimes m}$, which has operator norm one.

Let $S=\epsilon\otimes\epsilon$, $\epsilon=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$, and $\widetilde N=S\bar N S$. Let $p_1\le p_2\le p_3\le p_4$ be the square roots of the eigenvalues of $N_0\widetilde N_0$. Clearly $p_1\ge2^{-m}$ by similarity to the positive matrix $N_0^{1/2}\widetilde N_0 N_0^{1/2}$. The determinant-one local normal form of [bell-projection.md, Section 1](bell-projection.md) applies verbatim to this positive definite four-by-four matrix. For clarity, minimize trace under independent determinant-one filters on the two labels. The positive lower bound gives attainment by compact sublevels. Variation by traceless Hermitians makes both reductions scalar, $t I$, $2t=\sum p_j$. Indeed scalar reductions make the filtered matrix spin invariant, so its eigenvalues are precisely the $p_j$, since the spin product changes by similarity. In these coordinates the partial transpose is spin invariant too and a unitary conjugate of $tI-N_{\rm filtered}$, by $\epsilon D^T\epsilon^T=\operatorname{Tr}(D)I-D$. The filter for the partial transpose is conjugated on the second label and again has determinant one there. Thus $(t-p_1)^2$ is an eigenvalue of $T_0\widetilde T_0$ and is at most one. It follows that
$$
                   3p_2-p_1\le 2(t-p_1)\le2\le8p_1 .
$$
Hence $p_2\le3p_1$, also on the original lists since the ratio is invariant under nonsingular filters. Section 1 of [one-site.md](one-site.md) now gives (3). Its quaternion calculation uses only the matrix $N$ and this ratio. All strict upper bounds there become weak upper bounds if $p_2=3p_1$. The separate three-site spectral certificate is unnecessary for the lemma.

## 3. Reduction to the lemma

Write $X_{ij}=A_i B_j^*$. For $u\in H_J\otimes\mathbb C^2$ use the two-column interpretation $U$ and define a Hermitian form
$$
               \langle u,Z_P u\rangle=q_{|J|}(U P^*).
$$
This is positive semidefinite by the lower-copy theorem. Factor $Z_P=D^*D$ into an output register $E$. On the two retained $A$ rows put $y_i=(D\otimes I_{H_I}) A_i$, using the same ordering of the label. Then on indices 1 and 2 we have
$$
               b_3(X_{ij},X_{kl})=N_{il,kj}=T_{ij,kl}              \tag{4}
$$
for the preceding lemma with $m=|I|$. Indeed for a pair of simple tensors $A_i=u_i\otimes v_i,\ A_k=u_k\otimes v_k$ the left side is the product of $\langle D u_i,D u_k\rangle$ and $\langle v_i\otimes z_l,P_m(v_k\otimes z_j)\rangle$. Expand by sesquilinearity. Thus $a=\sum_{i,j=1,2}q_3(X_{ij}),\ c=q_3(X_{11}+X_{22}),\ d_i=q_3(X_{ii})$. A common unitary column change in the lemma is realized by a common change on the retained row labels of $A,B$. The off-square sum on the right of (2) is unchanged.

For completeness let $x_0=q_3(X_{00})$, $b_0$ be the right side of (2) and $R=X_{11}+X_{22}$. For positive probabilities $\pi_i$ choose $i\in\{1,2\}$ with these probabilities, and let $w$ be a uniformly random fourth root of unity divided by $\sqrt{\pi_i}$. The matrix
$$
               X_{00}+w X_{i0}-\bar w X_{0i}-|w|^2 X_{ii}
$$
has rank at most two. Averaging its nonnegative three-site value and taking the infimum over $\pi_i$ gives
$$
      2\operatorname{Re}b_3(X_{00},R)
                   \le x_0+b_0+(\sqrt{d_1}+\sqrt{d_2})^2 .
$$
Combine (3) with the recursion
$2q_4=x_0+2b_0+2a-c-2\operatorname{Re}b_3(X_{00},R)$ to obtain (2).

## 4. Equality without a strict spectral inequality

In fact, for **any** rank-two four-copy matrix of value zero, if $b_0=0$ in some common basis, it is a spin wedge. We may exclude planes with a one-site factored vector by [thin-zeros.md](thin-zeros.md), and assume both planes have full local support. Write $L_u=\operatorname{diag}(u,1,1)$ at the distinguished site, $u>0$. The values of
$$
                    C(u)=L_u C L_u^{-1}
$$
are all zero. Indeed the diagonal sum is unchanged and only blocks of zero three-copy value are rescaled. Now $C(u)/u$ converges to the single block row with blocks $0,X_{01},X_{02}$. This limit is nonzero. The stack of $B_1,B_2$ has column rank two since otherwise a nonzero vector of the co-range would factor at the distinguished site, and $A_0\ne0$. The limit has rank at most two and is a zero by continuity, hence rank two by strict rank-one positivity. Being thin, it is a spin wedge by [thin-zeros.md](thin-zeros.md). Section 6 of [spin-neighborhood.md](spin-neighborhood.md) puts all nearby zeros in that family, and in particular they are thin at some site. Invertible single-site filters preserve all local support dimensions. Thus $C$ itself is thin, proving the assertion by the same classification. This applies when the four-copy value vanishes in (2).

The scaling also yields an independent bound for a one-sided orthogonal family of slice zeros. If $q_3(X_{01})=q_3(X_{02})=0$ and the displayed limiting block row is nonzero, it is a thin zero. For large $u$, local positivity gives $q_4(C(u))\ge0$. Letting $u\to\infty$ gives $q_4(C)\ge q_3(X_{10})+q_3(X_{20})$.

## 5. Conditional nullity

Use $X(x)=\sum_i x_i A_i,\ Y(y)=\sum_i y_i B_i$ and $y^*K(x)y=q_3(X(x)Y(y)^*)$ as in [slice-kernels.md](slice-kernels.md). Assume neither plane thin nor containing a one-site factored vector. If $X(x)=uv^*$ has rank one, the zero labels of $K(x)$ are precisely those with $Y(y)v=0$ by strict rank-one positivity. Two independent labels would make $Bv\ne0$ factor at this site. A zero row $X(x)=0$ at nonzero $x$ is excluded by full local support.

For rank-two $X(x)$, a two-dimensional space of zero labels gives two independent rows $Y(y_1),Y(y_2)$ sharing a common nonempty active factor $P$, by (2) of [slice-kernels.md](slice-kernels.md). We may choose $y_1,y_2$ orthonormal. Hence (1) holds in their basis, proving Corollary 2. In particular the identical-singularity theorem there can now be proved directly. If no direction has nullity two or more, identical singularity gives a continuous map into $\mathbb{CP}^2$ by the kernel line everywhere. A fixed point gives an aligned zero and the conclusion by Section 2 of that note.

The family of planes satisfying (1) is compact. Use orthonormal frames for the plane and the chosen local rows. Condition (1) is flattening rank at most one across $J$ with the column label versus $I$ with the retained row label. One takes a finite union over $J$ and the distinguished site. By the same compactness argument as in [spin-neighborhood.md](spin-neighborhood.md), there is a uniform open neighborhood of this family on either side where the four-copy form remains nonnegative and all zeros are spin wedges. The radius is existential.

## 6. Example and replay

For an exact example let $u=|0\rangle,\ v=|1\rangle,\ w=|2\rangle$, $P=[u,v]$, $R=[v,w]$, $z=\sum_{i=0}^2|i,i\rangle$, $s=\sum_{i=0}^2|i,i+1\bmod3\rangle$ and $D=w\otimes[|00\rangle,|01\rangle]$. Take
$$
          A=(P\otimes z,D,R\otimes s),\qquad
          B=(D,P\otimes z,P\otimes s)
$$
as stacked rows. Every nonzero combination of the two columns of either factor has rank at least two across every one-site cut. At the distinguished site the $D$ row and the $P\otimes z$ row are nonzero and orthogonal. On the next site they give independent local vectors, since $w$ is orthogonal to the columns of $P$. On the last two sites the $P\otimes z$ row alone has rank three at each site. The union of the supports on the second site includes $u,v,w$; at the first site the three rows are independent as arrays. Thus both planes have full local support. The matrix is non-Hermitian.

Run `python -B check_two_row.py` with NumPy, check_bell.py and check_slice_kernels.py. The example gives $16q_4=510,\ 8K(e_0)=\operatorname{diag}(34,0,0)$ in the real coordinates, and only one singular matrix in the 210-point test. It therefore illustrates the additional coverage of Corollary 2. The example calculations of the values and determinants use the Gaussian-integer method of [slice-kernels.md, Section 7](slice-kernels.md). In 72 further seed-fixed numerical trials with 0, 1 and 2 remaining spectator sites, (4) agreed to within $4\cdot10^{-15}$, and the spectral bounds passed whenever there were two independent lists. See check_two_row.log.
