# A two-plane spectral test for a four-copy projection

## Result and scope

Use $q_m$ and its polarization $b_m$ at $t=1/2$ as in the [singular-gap note](singular-gap.md), with $b_m(X,Y)=\langle X,{\cal M}_{1/2}Y\rangle$ on the m-site space. Throughout this note $1\le m\le3$. We use the [verified three-copy theorem](../verification.md) and its lower-copy consequences. Let $H=(\mathbb C^3)^{\otimes m}$, $P=(I-F/2)^{\otimes m}$ on $H\otimes H$. Given $y_i,z_i\in H$ for $i=0,1,2$, set
$$
 C=y_1z_1^*+y_2z_2^*,\qquad D=y_0z_0^*,\qquad
 A=\sum_{i,j=1}^2 q_m(y_i z_j^*).
$$

When each of the two lists with indices 1 and 2 has rank two, choose orthonormal column frames $U,V$ for their respective spans. Form the four-by-four compression
$$
 N_0=(U\otimes V)^*P(U\otimes V),\qquad
 J=\epsilon\otimes\epsilon,\qquad
 \epsilon=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
Let $p_1\le p_2\le p_3\le p_4$ be the positive square roots of the eigenvalues of $N_0J\overline{N_0}J$. They are unchanged by the choice of orthonormal frames.

**Theorem.** If $p_2\le 3p_1$, then
$$
                |b_m(D,C)|^2\le q_m(D)\big(2A-q_m(C)\big).       \tag{1}
$$
If either list has rank below two, (1) holds without a condition. The theorem applies to arbitrary complex planes, including planes with no product vector. The companion [integer certificate](bell-proof.md) proves the spectral condition strictly for every pair of planes on up to three sites.

For the four-copy consequence write $R=yz^*$ with $y=\sum_{i=0}^2 |i\rangle y_i$ and $z=\sum_{i=0}^2 |i\rangle z_i$. If the condition holds, then $q_4(R+E)\ge0$ for every rank-one $E$ supported at this distinguished site from $\operatorname{span}\{1,2\}$ to $\mathbb C|0\rangle$. The condition only involves the four slices with indices 1 and 2, leaving $y_0,z_0$ unrestricted. The adjoint and simultaneous unitary changes of basis at this site are allowed. See the projection identity at the end. Arbitrary four-copy matrices need not admit such a decomposition.

## 1. Normalizing two planes

For a two-qubit operator write $\widetilde N=J\overline N J$. If $S=X\otimes Y$ and $\det X=\det Y=1$, then $S^TJS=J$, so $N\widetilde N$ and $(S^*NS)\widetilde{(S^*NS)}$ are similar via $S^*$. This also holds for local unitaries since their global phases cancel. Here and below superscript $T$ is plain transpose and $*$ denotes conjugate transpose.

Choose $X,Y$ of determinant one minimizing $\operatorname{Tr}(S^*N_0S)$. A minimum exists since $N_0\ge 2^{-m}I$, so a trace sublevel bounds $\|X\|_F^2\|Y\|_F^2$ and each factor is at least two. Varying on the right by exponentials of traceless Hermitian matrices shows that $N=S^*N_0S$ has both one-qubit reductions equal to $tI$, where $2t=\operatorname{Tr}N$. Define $T=N^\Gamma$, transposing the second factor. Both $N,T$ are fixed by the spin flip. Indeed in the Pauli expansion the two local linear terms vanish, and the spin flip changes the sign of each individual Pauli factor.

In the column frames $U'=UX,\ V'=VY$, for every two-by-two matrix $L$,
$$
 q_m(U' L V'^*)=\langle\operatorname{vec} L,T\operatorname{vec} L\rangle,\qquad
 \operatorname{vec} L=\sum_{ij}L_{ij}|i,j\rangle.
$$
In particular $T\ge0$ by the lower-copy theorem. Set $B=(I\otimes\epsilon)N(I\otimes\epsilon^T)$. Since $\epsilon K^T\epsilon^T=(\operatorname{Tr}K)I-K$ on two-by-two matrices, we have $B=tI-T$.

Use the orthonormal matrix basis $I,i\sigma_x,i\sigma_y,i\sigma_z$, each divided by $\sqrt{2}$. These vectors are fixed under $v\mapsto J\bar v$ and $2\det L=z^Tz$ in their coordinates $z$. Thus $B,T$ are real symmetric here. Diagonalize $B$ by a further real orthogonal change. The eigenvalues of $N$ are $p_i$ by spin-flip invariance and the similarity above. In these final coordinates write
$$
 B=\operatorname{diag}(p_i),\qquad T=tI-B,\qquad 2t=\sum_i p_i.
$$
We will use
$$
 p_4\le p_1+p_2+p_3,\qquad p_1\ge2^{-m},\qquad
                g=p_4-p_1\le1\le 8p_1 .                    \tag{2}
$$
The first follows from $T\ge0$. The second follows from the minimum singular values of $N_0,\widetilde N_0$. For the third, $T_0=N_0^\Gamma$ is a compression of $(I-|\Omega\rangle\langle\Omega|/2)^{\otimes m}$ in the orthonormal frames $U,\overline V$, so $\|T_0\|_{\rm op}\le1$. The same product similarity with $X\otimes\overline Y$ shows $\|T\|_{\rm op}^2\le1$ since $T=\widetilde T$. Its spectral width is $g$.

## 2. A decomposition with a chosen direction

Write $[y_1,y_2]=U'K$, $[z_1,z_2]=V'L$, and $Z=KL^*$, so $C=U' Z V'^*$. If either list is dependent, $C$ has rank at most one. Then $|b_m(D,C)|^2\le q_m(D)q_m(C)$ by applying the lower-copy theorem on their span. Also
$$
       A-q_m(C)=\langle y_1\otimes z_2-y_2\otimes z_1,
                P(y_1\otimes z_2-y_2\otimes z_1)\rangle\ge0.       \tag{3}
$$
This proves the dependent case, with (3) following by expansion.

Otherwise the vector on the right of (3) has coefficient matrix $K\epsilon L^T=W\epsilon$ in the new frames, with $W=(\det L)KL^{-1}$. Let $d=2|\det Z|=2|\det W|>0$. Divide both matrices by $\sqrt d$ and choose phases so the resulting matrices $Z',W'$ each have determinant $1/2$ and
$$
                  W'=Z'H,\qquad H=|\det L|(LL^*)^{-1}>0,\quad\det H=1 .
$$
Let $z,w$ be their final coordinates. Then $z^Tz=w^Tw=1$, $q_m(C)=d\,z^*Tz$, and $A-q_m(C)=d\,w^*Bw$.

For any real unit $h$ perpendicular to $a=\operatorname{Re}z$, the equation
$$
                    (z+i s h)^T(z+i s h)=0
$$
has two real roots $s_+,s_-$ of opposite signs with product $-1$. Take the unique probability distribution on these roots with mean zero. Its second moment is one. The corresponding random matrices have rank at most one and average $Z'$. By lower-copy positivity for their combinations with $D$, linearity and scalar Cauchy–Schwarz,
$$
           |b_m(D,C)|^2\le q_m(D)\,d\,(z^*Tz+h^TTh).             \tag{4}
$$
It suffices to find one such $h$ with $h^TTh\le2w^*Bw$.

## 3. The scalar estimate

Write $w=c+i f$ with $c,f$ real. Then $c\perp f$, $\|c\|^2=1+\|f\|^2$. Put
$$
  u=w^*Bw-p_1,\quad x=a_4^2/\|a\|^2,\quad
  \ell=p_4-p_3,\quad b=3p_1-p_2\ge0 .
$$
Right multiplication by $H^{-1}$ in the chosen basis has form $\cosh(s)I+i\sinh(s)J_0$ for a real orthogonal skew matrix $J_0$. To see this, express $H^{-1}=\cosh(s)I+\sinh(s)(n\cdot\sigma)$ for a real unit $n$. Right multiplication by $-i n\cdot\sigma$ preserves the real quaternion basis span, is unitary and squares to $-I$. A real basis rotation preserves these properties. Therefore $a/\cosh(s)$ is within $\|f\|$ of $c$. The sine of the angle between $a,c$ is at most $\|f\|/\|c\|$. Resolving the unit vector in the direction of $a$ along and orthogonally to $c$ gives
$$
              \sqrt x\le (|c_4|+\|f\|)/\|c\|\le |c_4|+\|f\|.    \tag{5}
$$

The largest Rayleigh quotient of $B$ on $a^\perp$ is at least $p_3$ by dimension and at least $p_4-gx$ by projecting the last coordinate vector there. For $x=1$ the latter bound is just $p_1$. If no $h$ works in (4), both lower bounds must be strictly below $t-2p_1-2u$, whence
$$
             4u<\ell-b,\qquad 2gx>\ell+b+4u.                    \tag{6}
$$
In particular $gx>4u+b$. We show this is impossible.

* We have $u\ge g c_4^2+2p_1\|f\|^2$. By (5) and weighted Cauchy–Schwarz this gives $gx\le(1+g/(2p_1))u$. For $g\le6p_1$ this is at most $4u$.
* If $p_2\le2p_1$, (2) gives $\ell\le p_1+p_2$, so (6) forces $u<(p_2-p_1)/2\le p_1/2\le b$. The same estimate and $g\le8p_1$ give $gx\le5u\le4u+b$.
* Otherwise $g>6p_1,\ 2\le v=p_2/p_1\le3$. We have
$$
 u\ge(p_4-p_2)c_4^2+(p_1+p_2)\|f\|^2.
$$
Indeed replace the last entry of $B$ by $p_2$. The Rayleigh quotients in the two orthogonal directions $c,f$ sum to at least $p_1+p_2$, with the $c$-direction carrying one additional unit of squared length. The conclusion also holds if $f=0$. Applying (5) once more,
$$
 gx\le \left(\frac{g}{g-(p_2-p_1)}+\frac{g}{p_1+p_2}\right)u
 \le \left(\frac{6}{7-v}+\frac{8}{1+v}\right)u\le\frac{58}{15}u .
$$
The last function is convex and the larger endpoint is $v=2$.

This contradicts (6), proving (1).

## 4. Return to four copies

At the extra site put $\mathcal L(X)=(\Pi_0\otimes I)X(\Pi_{\{1,2\}}\otimes I)$. This is an orthogonal projection that commutes with the form operator. Direct expansion gives
$$
 2(q_{m+1}(R)-q_{m+1}(\mathcal L R))
 =q_m(D)+2\sum_{i=1}^2 q_m(y_i z_0^*)+2A-q_m(C)-2\operatorname{Re}b_m(D,C).
$$
The right side is nonnegative by (1) and (3). As $E=\mathcal L E$, adding $E$ changes only the projected part. That part is nonnegative by the lower-copy theorem on each surviving slice of $E+\mathcal L R$. This proves the stated four-copy consequence.

## Reproduction

Run [check_bell.py](check_bell.py) with Python 3 and NumPy. For the exact integer replay see [Section 5 of the certificate proof](bell-proof.md).

## 5. An equivalent norm formulation of the spectral hypothesis

There is a simple interpretation of the hypothesis independent of the proof of (1). On the tensor product of the two planes, with the ordinary second factor (no conjugation), take the norm $\|\psi\|_P^2=\langle\psi,P\psi\rangle$ and set
$$
 \pi_P(\psi)=\inf\left\{\sum_j\|\xi_j\|_P:\ \psi=\sum_j\xi_j,\quad
       \xi_j\text{ product vectors within these two planes}\right\}.
$$
Then
$$
                         \sup_{\psi\ne0}\frac{\pi_P(\psi)^2}{\|\psi\|_P^2}
                           =1+\frac{p_2}{p_1}.                    \tag{7}
$$
In particular the hypothesis in the theorem is equivalent to $\pi_P\le 2\|\cdot\|_P$. The identity (7) only needs strict positivity of the compressed two-qubit form.

Use the same determinant-one normalization and real orthogonal rotation to diagonalize the form itself in the quaternion basis. Product vectors are precisely the nonzero vectors with $z^Tz=0$. For a nonproduct vector scale to $z^Tz=1$. In the two-root construction choose $h$ in the real span of the first two basis vectors and orthogonal to $\operatorname{Re}z$. The average squared norm in the decomposition is at most $z^*Bz+p_2$. Cauchy–Schwarz gives the corresponding bound on the squared cost. As $z^*Bz\ge p_1$, this gives the upper bound in (7). For the first coordinate vector, every product summand $v$ has $|v_1|^2\le\sum_{j>1}|v_j|^2$, hence $v^*Bv\ge(p_1+p_2)|v_1|^2$. The triangle inequality gives the matching lower bound, attained by the summands $(e_1\pm i e_2)/2$.
