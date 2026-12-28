# An explicit ball around every four-copy spin zero

28 December 2026. Use $q_n=q_n(1/2,\cdot)$, $M_n$ and $b_n$ as in [spin-neighborhood.md](spin-neighborhood.md). All physical sites in this note are qutrits. Distances between matrices are Frobenius distances.

**Result.** If $C_*$ is a unit spin-wedge zero and $C$ has unit norm and complex rank at most two on four qutrits, then
$$
 \|C-C_*\|_F\le \frac1{6100000}\quad\Longrightarrow\quad q_4(C)\ge0.       \tag{1}
$$
In fact the proof gives a positive lower bound times the omitted row size whenever it is nonzero. Thus every negative witness, after normalization, must lie outside the union of these balls. The result gives a radius in matrix space. The earlier neighborhood theorem also gives neighborhoods in plane space without an explicit radius. There is no claim of full coverage.

The [spin-wedge family](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md) may be written as follows. On $k\ge1$ active qubit subspaces fix a two-column array $F$ with $F^*F=I_2/2$. Put $E=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$, $J=E^{\otimes k}$, $\widehat F=J\bar F E^T$. Use common isometric embeddings of the qubits into their qutrits. For unit spectator vectors $s,t$ on the other $r=n-k$ sites take
$$
 A_*=F\otimes s,\qquad B_*=\widehat F\otimes t,\qquad
 C_*=\sqrt2 A_* B_*^* .
$$
Phases may be absorbed in the factors. An arbitrary independent pair in the wedge gives this description after a change of basis, since the exterior product changes by the determinant.

## 1. A local quadratic form

At an active site let $A_j,B_j$ be the three rows of two arrays $A,B$. These rows are themselves two-column arrays on the remaining sites. Put $T=\sum_j A_j B_j^*$ and use primes for the forms on the remaining sites. For $Z=(X,Y)$ put
$$
 H_{A,B}(Z)=\sum_j\{q'(XB_j^*)+q'(A_jY^*)\}
                 -\operatorname{Re} b'(XY^*,T).
$$
This Hermitian quadratic form is unchanged by a common unitary rotation of the three rows. At the center write $H_*=H_{A_*,B_*}$. The two active rows of $F$ are $L,R$. Use independent covectors $z$ at the other $m=k-1$ qubits and define
$$
 d(z)=\det(L(z),R(z)),\qquad w=\|d\|^2 .
$$
This is the squared coefficient norm in $(\operatorname{Sym}^2\mathbb C^2)^{\otimes m}$ with the induced tensor norm. Let $\mathcal U$ be the span of the two stacked active row pairs of $A_*,B_*$. We will prove
$$
              H_*(Z)\ge \frac{w}{2^r 30^m}\,
                              \operatorname{dist}(Z,\mathcal U)^2 .       \tag{2}
$$
This estimate applies to any number of qutrits. We need it only at a site with $w>0$.

### Two elementary coefficient estimates

Use the analogous symmetric coefficient norm at other multidegrees, with multiplication given by orthogonal symmetrization within each variable. Multiplication of scalar forms has norm at most the product of norms. If $d$ has degree two in each of $m$ variables and $X$ has degree one at $l$ of them and zero at the others, then
$$
                 \|dX\|^2\ge 3^{-l}\|d\|^2\|X\|^2 .                    \tag{3}
$$
Take the inner product of the unsymmetrized product with its symmetrization. In each shared variable the identity and within-pair transposition together have weight $1/3$. Each other term is, up to within-pair permutations, a swap of a subset of indices between the two coefficient tensors. Its expectation is the trace of a product of positive reduced matrices. Sum over components for vector-valued $X$.

Use the measure $d\nu=\prod_{j=1}^m 3\,d\mu(z_j)$ on unit complex qubit covectors, with $\mu$ Haar probability. Then $\int |N(z)|^2 d\nu=\|N\|^2$ at multidegree two. If $v(z)=\bigotimes z_j^{\otimes2}$ in ket coordinates, then every matrix $D$ on this coefficient space obeys
$$
           \int |v(z)^*D v(z)|^2\,d\nu\ \ge 10^{-m}\|D\|_F^2.        \tag{4}
$$
For one variable use $v=(z_0^2,\sqrt2 z_0z_1,z_1^2)$. Under Haar probability the diagonal entries of $D$ have Gram matrix with rows $(1/5,1/10,1/30),(1/10,2/15,1/10),(1/30,1/10,1/5)$. Each first off-diagonal gives the two-by-two matrix with diagonal $1/10$ and off-diagonal $1/15$. Each far off-diagonal gives $1/30$. Different offsets are orthogonal by phases. These entries follow by integrating over uniform $|z_0|^2$ on $[0,1]$. The smallest eigenvalue is $1/30$. Multiply by 3 and tensor the frames to get (4).

### The active part of (2)

First take $r=0$ and the sector inside the other qubits. Write $Y=\widehat Z_0$ using the hat on those $m$ sites. In the notation of [the extra-row calculation, Section 3.1](spin-neighborhood.md), form the four degree-two polynomials
$$
 N_1=\det(X,R),\quad N_2=\det(L,X),\qquad
 M_1=\det(L,Z_0),\quad M_2=-\det(Z_0,R).
$$
Here and below the determinants use matching covectors. The two center rows are $(L,\widehat R),(R,-\widehat L)$. The integral there, obtained by rotating the qubit traceless projections to symmetric squares, is precisely
$$
 H_*(Z)=\sum_{j=1,2}\int
       \frac{|N_j\bar d-\overline{M_j}d|^2}{|d|^2}\,d\nu .             \tag{5}
$$
The zero set of the nonzero polynomial $d$ is null. Since $|d(z)|^2\le w$, each integral is at least $10^{-m}\|N_j d^*-d M_j^*\|_F^2/w$ by (4). Decompose $N_j=\alpha d+N^\perp,\ M_j=\beta d+M^\perp$. The squared matrix norm divided by $w$ is
$$
    w|\alpha-\bar\beta|^2+\|N^\perp\|^2+\|M^\perp\|^2
       \ \ge\ \min_c\{\|N_j-cd\|^2+\|M_j-\bar c d\|^2\}.
$$
Subtract the linear combination of the two center rows with these minimizing coefficients. This changes the four polynomials to the residuals in braces. On the resulting arrays use
$$
         d X=N_1 L+N_2 R,\qquad d Z_0=-M_2 L+M_1 R .
$$
By upper contraction of multiplication, Cauchy–Schwarz, and $\|L\|^2+\|R\|^2=1$, the sum of the four residual norms squared dominates $\|dX\|^2+\|dZ_0\|^2$ on these arrays. Now (3) proves (2) in this sector. The two diagonal forms of $H_*$ separately dominate $3^{-m}w$ times the input norm squared by the same determinant identities, using just $\int\sum |N_j|^2$ or $\int\sum |M_j|^2$.

For a sector outside $h\ge1$ of the other qubits, [Section 3.1](spin-neighborhood.md) bounds the form below by $1-2^{-h}$ times its diagonal part. In detail, the cross term traces the lost qubits at cost $2^{-h}$, pairing their basis words by the signed permutation $E^{\otimes h}$. The determinant identity
$$
 |\det(X,Z_0)\det(L_a,R_b)|\le
 |\det(X,L_a)\det(Z_0,R_b)|+|\det(X,R_b)\det(Z_0,L_a)|
$$
and $2uv\le u^2+v^2$ bound each of the two summed orders by half of the diagonal integrand before that cost. The diagonal part sums the squared determinant norms with the lost labels free. These are exactly the coefficient norms in the preceding argument with $X,Z_0$ independent of the lost variables. Thus (3) gives the factor $3^{-(m-h)} w$. This proves (2) and the separate diagonal bounds on these sectors as well. Different sets of lost qubits do not couple because off-block matrix units have zero trace.

### Spectators

The spectator form on a dyad has the positive metric $P=\bigotimes_{j=1}^r(I-F_j/2)\succeq2^{-r}I$ where each $F_j$ swaps a spectator site. The full $H_*$ is the pullback of the active form tensored with $P$, under the two spectator embeddings $u\mapsto u\otimes t,\ v\mapsto s\otimes v$. For the mixed term this uses $b_r(uv^*,st^*)=\langle u\otimes t,P(s\otimes v)\rangle$. By positivity of the active form we can replace $P$ by $2^{-r}I$ for a lower bound. Along $s\otimes t$ use the active estimate, and on the two orthogonal remaining images use the separate diagonal bounds. This proves (2).

## 2. Selecting a site

On two copies of $F$, including the qubit label $Q$, measure the commuting symmetric and alternating projections at every site. The probability of the alternating outcome at $Q$ is $1/4$ since the marginal is $I/2$. On that event the number of physical alternating outcomes is odd by total symmetry. The joint probability that only $i$ alternates among physical sites and that $Q$ alternates equals $w_i$, the squared determinant norm at $i$. The two normalized alternating contractions give exactly the determinant, and the other symmetrizations give its coefficient tensor. For $k=1,2$, $\sum_i w_i=1/4$.

For $k\ge3$ write $a_i$ for the Bloch vector of site $i$, and $T_i$ for the three-by-three matrix of expectations of $\sigma_\alpha^{(i)}\sigma_\beta^{(Q)}$ with the three Pauli matrices. The joint probability of alternating outcomes at $i,Q$, now with no other condition, is
$$
 \frac{1-\operatorname{Tr}\rho_i^2-\operatorname{Tr}\rho_Q^2
                   +\operatorname{Tr}\rho_{iQ}^2}{4}
        =\frac{1-\|a_i\|^2+\|T_i\|_F^2}{16}.
$$
We have $\sum_i\|T_i\|_F^2\le k$. Indeed partition the Pauli products into $k$ classes indexed cyclically by $j$. For each $\beta=0,1,2$, put the three products with that qubit direction and $i=j+\beta\bmod k$ in class $j$. In each class all nine operators anticommute pairwise. Their sum weighted by their own expectations squares to the sum of the squared expectations times identity, so that sum is at most one.

Write $P_1=\sum_i w_i$. The summed joint probabilities are at most $k/8$, and at least $P_1+3(1/4-P_1)$. Thus $P_1\ge(6-k)/16$. In particular for $k=1,2,3,4$ one can take $w_i\ge1/4,1/8,1/16,1/32$, respectively. With $n=4$ equation (2) therefore gives a gap
$$
            g=\frac1{32\cdot30^3}=\frac1{864000}                    \tag{6}
$$
on the orthogonal complement of the two center rows at some site. The same calculation gives $w_i\ge1/80$ at some site for $k=5$.

## 3. The ball

Take a two-plane containing the range of $C$, with projection $P$. Choose $A$ an isometry onto it divided by $\sqrt2$, oriented by the polar decomposition for least distance to $A_*$. Set $B=\sqrt2 C^*A$, so $C/\sqrt2=AB^*$ and $\|A\|=\|B\|=1$. All unmarked norms of arrays are Frobenius norms. With $\epsilon=\|C-C_*\|$,
$$
 \|A-A_*\|\le\sqrt2\|(I-P)A_*\|\le\sqrt2\epsilon,\qquad
 \|B-B_*\|\le\epsilon+\|A-A_*\|.
$$
The first inequality follows from $1-\cos\theta\le1-\cos^2\theta$ for principal angles. We used $A_*A_*^*=C_*C_*^*$, $\|C_*\|_{\rm op}=\|A\|_{\rm op}=1/\sqrt2$. Put $\delta=(\|A-A_*\|^2+\|B-B_*\|^2)^{1/2}\le3\epsilon$.

At the site selected above, choose a unit direction for which the corresponding stacked row $Z=(X,Y)$ of $A,B$ is orthogonal to both center rows. Two homogeneous constraints on the three row coefficients always allow this. Since the center's row in that direction belongs to $\mathcal U$, $\|Z\|\le\delta$. Take this direction last in the local basis and let $K$ be the retained two-by-two square of blocks of $AB^*$. Direct expansion gives
$$
             q_n(AB^*)=q_n(K)+H_{A,B}(Z)-\tfrac12q'(XY^*).
$$
Here the form $H$ includes all three rows. The retained square has $q_n(K)\ge0$ by the qubit decomposition in [adaptive-qubit.md](adaptive-qubit.md) under the [verified three-copy theorem](../verification.md). This is the only use of that theorem.

The operator norm of $M_{n-1}$ on qutrits is one. For $\|Z\|=1$, put $x=\|X\|, y=\|Y\|$. Applying the triangle and Cauchy–Schwarz inequalities to the two sums and to $T$ gives
$$
 |H_{A,B}(Z)-H_*(Z)|
 \le (2y^2+xy)\|A-A_*\|+(2x^2+xy)\|B-B_*\|\le(9/4)\delta .
$$
Indeed the sum of the squared coefficients is $4+4xy-6x^2y^2\le14/3$. Also $q'(XY^*)\le\|Z\|^4/4$ for general $Z$. Using (2) we get
$$
      q_4(C)\ge2\left(g-\tfrac94\delta-\tfrac18\delta^2\right)\|Z\|^2 .       \tag{7}
$$
The bracket is positive under (1). For $\epsilon\le1/12500000$ it is at least $g/2$. The chosen row may vanish, which is precisely a case of simultaneous local compression. Neither stationarity nor a known classification of all zeros is required.

For larger $n$ one may use (7) with the gap in (2) at the chosen center and the lower-copy endpoint as an additional hypothesis. The estimate in (6) is specific to four qutrits.

## Checks

Run `python -B check_row_gap.py` with NumPy, check_joint.py and check_adaptive.py. The script checks the final radius arithmetic as fractions. It also forms the coupled matrix directly, tests the two-dimensional kernel, the estimates, the row rotation and the identity in Section 3 on 60 complex cases with one to four sites. The output is check_row_gap.log. The numerical examples are consistency checks only.
