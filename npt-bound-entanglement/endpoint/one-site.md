# One factor at one site suffices for four qutrit Werner copies

This note uses the [certified two-plane spectral inequality](bell-proof.md) and the verified [three-copy theorem](../verification.md). It supersedes the orthogonal-local-support hypothesis in Corollary 2 of the spectral note. It does not require the scalar estimates in Sections 2 and 3 of [the earlier analytic proof](bell-projection.md).

Let $H_m=(\mathbb C^3)^{\otimes m}$, $P_m=(I-F/2)^{\otimes m}$. Use the endpoint form
$$
 q_m(C)=\sum_{J\subseteq[m]}(-1/2)^{|J|}\|\operatorname{Tr}_J C\|_F^2
$$
and its polarization $b_m$, conjugate-linear in the first entry. In particular $b_m(uv^*,xy^*)=\langle u\otimes y,P_m(x\otimes v)\rangle$.

**Theorem.** If $C$ has rank at most two on four qutrits and its range or co-range contains a nonzero vector $e\otimes u$ across a single site versus the other three, then $q_4(C)\ge0$. Both the other vector in the plane and the opposite plane are unrestricted. Thus any negative rank-two example must have the property that **every** nonzero vector on **both** sides has Schmidt rank at least two across **each** one-site cut.

Rank one alone always has $q_4(C)\ge\|C\|_F^2/16$. The zero matrix is included. The rank-two result is proved below with a quantitative remainder. In particular the theorem allows a three-site vector $u$ genuinely entangled across every cut.

## 1. A choice of basis on two columns

For $m\le3$ let $Y=[y_1,y_2]$ and $Z=[z_1,z_2]$ be arbitrary two-column matrices with columns in $H_m$. Put $R_{ij}=y_i z_j^*$, $C'=R_{11}+R_{22}$, and $A=\sum_{i,j}q_m(R_{ij})$. Both $C'$ and $A$ are unchanged when replacing $Y,Z$ by $YU,ZU$ with the same two-by-two unitary $U$.

**Lemma.** There is a choice of this unitary for which
$$
       (\sqrt{q_m(R_{11})}+\sqrt{q_m(R_{22})})^2
                              \le 2A-q_m(C').                      \tag{1}
$$
For independent columns on both sides the inequality is strict.

If either list is dependent, make a column zero by a unitary mixing on that side and apply the same mixing on the other. Then $C'$ is at most one nonzero diagonal term and $A\ge q_m(C')$, proving (1).

Otherwise let $N=(Y\otimes Z)^*P_m(Y\otimes Z)$. Use a quaternion basis of two-by-two coefficient matrices, vectorized by $\operatorname{vec} K=\sum K_{ij}|ij\rangle$. The four matrices
$$
 \epsilon=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
 \qquad I,\quad i\sigma_z,\quad i\sigma_x
$$
are each divided by $\sqrt2$. Here $\sigma_z=\operatorname{diag}(1,-1)$ and $\sigma_x$ interchanges the coordinates. The first basis vector $e_0$ is the singlet, the other three span the triplet. Denote coordinates by $z$. In this basis $2\det K=z^T z$, and the spin flip is entrywise conjugation.

After a common positive rescaling, the matrix of $N$ in this basis has the form
$$
               N=O^* D O,\qquad O^T O=I,\qquad
 D=\operatorname{diag}(p_1,p_2,p_3,p_4),\quad p_2<3p_1 .
$$
In fact first choose orthonormal frames of the two planes. Any change of each frame by an invertible matrix is a scalar times a determinant-one change. The latter acts by a complex orthogonal matrix in these coordinates, since it preserves the determinant polynomial. Apply the normal form from [Section 1 of the spectral reduction](bell-projection.md) and use [Theorem 1](bell-proof.md). One may absorb the common positive scale into all four $p_i$ to recover the original $N$, as we do below.

Write $s=e_0^*Ne_0$, $w=O e_0=c+i d$ with $c,d$ real. Since $w^Tw=1$, we have $c^Td=0$, $\|c\|^2=1+\|d\|^2$ and $\delta=d^TDd\le s-p_1$. Choose a real unit vector $x$ supported in the first two coordinates of the **diagonal** basis with $x^Tc=0$. Put $r=x^T d$. Then
$$
 v=\frac{x-i r w}{\sqrt{1+r^2}},\quad v^T v=1,\quad w^T v=0.
$$
It follows that $z=O^T v$ belongs to the triplet and $z^T z=1$. Moreover
$$
 z^*Nz=v^*Dv
 \le\frac{p_2+2|r|\sqrt{p_2\delta}+r^2s}{1+r^2}<3s.               \tag{2}
$$
Indeed $2|r|\sqrt{p_2\delta}\le 2sr^2+p_2\delta/(2s)$, $p_2<3p_1$, and $s\ge p_1+\delta$.

Take a real orthonormal triplet basis $f_1,f_2,f_3$ with $z=\cosh(t)f_1+i\sinh(t)f_2$. This is possible by separating real and imaginary parts, including the case $t=0$. Let $a_j=f_j^*Nf_j$ and $k_{ij}=\operatorname{Im}(f_i^*Nf_j)$. Minimizing the hyperbolic quadratic over all real $t$ yields
$$
 \gamma=\tfrac12\left(\sqrt{(a_1+a_2)^2-4k_{12}^2}+a_1-a_2\right)
        \le z^*Nz<3s.                                              \tag{3}
$$
For $h=2,3$, with $i,j$ the other two indices, define
$$
        F_h=\sqrt{(a_i+a_j)^2-4k_{ij}^2}-a_h .
$$
Since $F_2\le a_1+a_3-a_2$, we have $F_2+F_3\le2\gamma$. Choose $h$ with $F_h\le\gamma$.

The orthogonal unit triplets $(f_i\pm i f_j)/\sqrt2$ have determinant zero. As symmetric rank-one coefficient matrices, they are up to phases $g_1\otimes g_1,g_2\otimes g_2$ for an orthonormal pair $g_1,g_2$. Thus the remaining triplet $f_h$ is a phase times $(g_1\otimes g_2+g_2\otimes g_1)/\sqrt2$. Use the common unitary with columns $g_1,g_2$. In the new columns put $d_j=q_m(R_{jj})$. Then
$$
 \begin{split}
 2\sqrt{d_1d_2}&=\sqrt{(a_i+a_j)^2-4k_{ij}^2},\\
 q_m(R_{12})+q_m(R_{21})&=a_h+s,\\
 2\operatorname{Re} b_m(R_{11},R_{22})&=a_h-s .
 \end{split}
$$
The last two identities use the sum and difference of $g_1\otimes g_2,g_2\otimes g_1$. The possible triplet-singlet coupling cancels. Consequently
$$
        2A-q_m(C')-(\sqrt{d_1}+\sqrt{d_2})^2=3s-F_h>0 ,
$$
as claimed. This proves the lemma.

## 2. A slicing inequality without an anchor assumption

Distinguish one site of any rank-at-most-two $C$ on $m+1$ sites, with $m\le3$. In an arbitrary common local basis write $C_{ij}$ for its matrix blocks. Set
$$
 X=C_{00},\quad U_i=C_{i0},\quad V_i=C_{0i},\quad R_{ij}=C_{ij}
 \quad (i,j=1,2).
$$
In this section the $R_{ij}$ may have rank two. Write $q=q_m$, $C'=R_{11}+R_{22},\ A=\sum_{i,j=1}^2 q(R_{ij})$, $d_i=q(R_{ii})$, $B=\sum_{i=1}^2(q(U_i)+q(V_i))$. All the individual slices have rank at most two, so their values are nonnegative.

For any weights $\pi_i>0,\ \pi_1+\pi_2=1$, sample $i$ with these probabilities and let $a$ be a uniform fourth root of unity divided by $\sqrt{\pi_i}$. Then
$$
 Z=X+aU_i-\bar a V_i-|a|^2 R_{ii}
$$
is a single row and column compression of $C$, hence has rank at most two. By averaging $q(Z)\ge0$,
$$
          q(X)+B+\sum_i d_i/\pi_i-2\operatorname{Re} b_m(X,C')\ge0 .
$$
The infimum over the weights is obtained with weights proportional to $\sqrt{d_i}$, or by a limit if a value is zero. The partial-trace recursion gives
$$
 2q_{m+1}(C)=q(X)+2B+2A-q(C')-2\operatorname{Re}b_m(X,C').
$$
Subtracting yields the general lower bound
$$
 \boxed{\,2q_{m+1}(C)\ge B+2A-q(C')-(\sqrt{d_1}+\sqrt{d_2})^2\,}.    \tag{4}
$$
No sign is required of $q(C')$, since $C'$ may have rank four.

## 3. Proof of the theorem

It suffices to handle the range by taking adjoints. Choose the distinguished basis with $e=|0\rangle$ and decompose
$$
                  C=(|0\rangle\otimes u)v^*+yz^*
$$
by using the factored vector as a member of a range basis. In the complementary two-by-two square of blocks we have $R_{ij}=y_i z_j^*$. Choose the common unitary from Section 1 in this complementary plane. This changes neither $B$ nor $A$ nor $C'$, by unitarity. Equations (1) and (4) give
$$
                  2 q_{m+1}(C)\ge B\ge0 .                         \tag{5}
$$
For $m=3$ this proves the theorem. When both complementary lists are independent, the first inequality is strict.

The argument actually applies whenever a common two-dimensional local compression of $C$ has rank at most one. For rank two this is equivalent to the stated condition. In a factorization $C=YZ^*$ with both maps injective on $\mathbb C^2$, if the two compressed maps still have rank two, their product has rank two. Otherwise a nonzero combination of one side is entirely in the removed line.

## 4. A test for unrestricted matrices

Fix a site and line, and let $K=(C_{ij})_{i,j=1,2}$ be the complementary compression as a single matrix on $\mathbb C^2\otimes H_m$. Let its two singular values be $\alpha\ge\beta\ge0$, padding with zeros. Then without any factorization hypothesis,
$$
 \boxed{\,2q_{m+1}(C)\ge B-\beta(2\alpha+\sqrt{4\alpha^2+\beta^2})\,}.  \tag{6}
$$
Thus for a negative example the right side must be strictly negative at every site and every line. The estimate can be checked by squared comparisons. Its scope is $m\le3$.

For a matrix $W$ on the compressed space set
$$
 L(W)=2\sum_{i,j=1}^2 q_m(W_{ij})-q_m(W_{11}+W_{22}),\qquad
 h(W)=\sqrt{q_m(W_{11})}+\sqrt{q_m(W_{22})}.
$$
On the span of two rank-one matrices the form $L$ is positive semidefinite and bounded above by twice the squared Frobenius norm. In fact its operator is $(2I-|\Omega_2\rangle\langle\Omega_2|)\otimes M_m$ in vectorized order, with $\Omega_2=|11\rangle+|22\rangle$ and $\|M_m\|_{\rm op}=1$. For positivity use the identity $2I-|\Omega_2\rangle\langle\Omega_2|=6\mathbb E |u\otimes\bar v\rangle\langle u\otimes\bar v|$ over Haar orthonormal pairs in dimension two. This follows from trace six, zero on $\Omega_2$ and unitary invariance on the traceless subspace. Equivalently, before partial transpose the average is $(2I-F)/6$, obtained by matching trace and swap expectation. Every slice against such a pair has rank at most two.

Write $K=\alpha D+\beta E$ with Frobenius-orthonormal unit dyads from a singular decomposition. The zero cases follow from (4) or (5), so assume $\beta>0$. Use the basis from Section 1 for $D$. Then $L(D)\ge h(D)^2$. For each of $D,E$, $h\le1$ by rank-one Cauchy–Schwarz on the site components and $q_m(W)\le\|W\|_F^2$. Also $h(K)\le\alpha h(D)+\beta h(E)$ since the form on each pair of diagonal slices is positive semidefinite by lower-copy positivity.

Put $e=L(E)\in[0,2]$. The compression of $L-I$ to the dyad span is a contraction. Applying it to $E$ shows that the absolute off-diagonal entry of $L$ is at most $\sqrt{1-(e-1)^2}$. We conclude
$$
 L(K)-h(K)^2\ge -2\alpha\beta(1+\sqrt{1-(e-1)^2})+\beta^2(e-1)
             \ge-2\alpha\beta-\beta\sqrt{4\alpha^2+\beta^2},
$$
by a two-dimensional scalar Cauchy–Schwarz inequality. This proves (6).

## 5. Verification

The integer proof in [bell-proof.md](bell-proof.md) supplies the only new computer-assisted input. The three-copy theorem is used for nonnegativity of slices, including compressions with unrelated complex row and column vectors. Run check_one_site.py with check_bell.py in the same directory and NumPy installed. The seeded tests reconstruct the diagonal coordinates by alternating determinant-one normalizations, build the two columns from the triplet null directions, and compare the slack and slice identity with direct physical evaluation. The regression uses absolute tolerance $10^{-7}$. See check_one_site.log. Its samples do not substitute for the proof.

