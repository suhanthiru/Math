# A quadratic bound near Werner zeros and its consequence for four copies

28 December 2026. The arguments in Sections 1 through 5 are analytic. The applications in Section 6 use the indicated lower-copy and equality theorems. The four-copy conclusion is local. It leaves a compact region of the unrestricted problem to investigate.

## 1. Statements

Use the endpoint convention
$$
 M_n=(\operatorname{id}-\tfrac12\operatorname{Tr}(\cdot)I)^{\otimes n},\qquad
 b_n(C,D)=\operatorname{Tr}(C^*M_n(D)),\qquad q_n(C)=b_n(C,C).
$$
The tensor product notation permits different finite local dimensions $d_i\ge2$. Let $\mathrm{EP}_S$ mean $q_{|S|}\ge0$ on every complex matrix of rank at most two on the indicated sites. For the empty set the form is the squared modulus. Write $E=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ and $J_L=E^{\otimes |L|}$.

The spin-wedge zeros of [Mishra and Senthilkumar, Section 8](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md) have the following form, using matched isometric embeddings of the displayed qubits at the sites of $J$, and writing the remaining sites as $I$.
$$
 C_*=(p r^T-r p^T)J_J^{-1}\otimes s t^*,
 \qquad p,r\in(\mathbb C^2)^{\otimes J}\ \text{independent},\quad s,t\ne0.
                                                               \tag{1}
$$
The superscript $T$ here means transpose. A nonzero scalar can be absorbed into the factors. For each active site $i$ write the two rows of the two-column array $[p,r]$ there as $L,R$. Contract every other active site against an independent complex covector, denoted collectively by $z$. The remaining rows $L(z),R(z)$ each have two entries. Call $i$ **essential** if the polynomial
$$
                         d_i(z)=\det(L(z),R(z))
$$
is nonzero as a polynomial. Section 2 shows how to take every site in $J$ essential.

For two planes $V,W$ and a site $i$ let
$$
 D_i(V,W)=\min_{\dim U=2}\operatorname{Tr}
       [(\Pi_{U^\perp}\otimes I)(P_V+P_W)],\qquad D(V,W)=\min_i D_i(V,W).
                                                               \tag{2}
$$
Here $P_V,P_W$ are the orthogonal projections and $U$ is local at $i$. The quantity $D_i$ is the sum of eigenvalues beyond the first two of the one-site reduction of $P_V+P_W$. It is zero precisely when a common two-dimensional local space suffices.

**Theorem 1.** Assume $\mathrm{EP}_I$ on the spectators alone, and every active site in (1) essential. There is a neighborhood of $C_*$ in the rank-two locus, and a constant $c>0$, such that for $V=\operatorname{ran} C,\ W=\operatorname{ran} C^*$,
$$
                      q_n(C)\ \ge\ c\|C\|_F^2 \sum_{i\in J}D_i(V,W). \tag{3}
$$
There is also a one-sided version. For $V$ in a neighborhood of $\operatorname{span}(p,r)\otimes s$, the estimate holds on all $C$ of rank two with this range, with one constant independent of $W$. It holds as well for all rank-one matrices with range in $V$ upon retaining only the $V$ term in (2). For a uniform rank-one assertion the constant can always be decreased.

In particular there is no lower-copy hypothesis when every site is essential. At arbitrary copy count the result also applies to qutrits with at most three spectators. The proof does not assume endpoint positivity at the intermediate copy counts.

**Theorem 2.** For four qutrits define $\mathcal P$ to be the compact set of two-planes containing a nonzero vector factoring across at least one site versus the other three. There are constants $c,\epsilon>0$ such that
$$
 \min\{\operatorname{dist}(V,\mathcal P),\operatorname{dist}(W,\mathcal P)\}
           <\epsilon
     \quad\Longrightarrow\quad
                q_4(C)\ge c\|C\|_F^2 D(V,W).                       \tag{4}
$$
Here and below use the Frobenius distance of projections. Every zero in this neighborhood has form (1). The same holds with $\mathcal P$ replaced by the planes thin at any site, meaning local support of dimension at most two. The constants need not agree between the two versions. In particular a sequence of negative four-copy witnesses cannot approach either family on either side. These constants are existential.

For two copies in every fixed finite local dimension, and for three qutrit copies, the estimate with $D(V,W)$ is global. This gives a positive dimension-dependent coefficient in the type of inequality in [Tomar, Conjecture 7.1](https://www.mefyi.com/papers/werner-endpoint-inequality/werner-endpoint-inequality.pdf#page=11). The coefficient $2^{-n}$ proposed there remains a separate question. [Tomar, Theorems 5.1 and 5.2](https://www.mefyi.com/papers/werner-endpoint-inequality/werner-endpoint-inequality.pdf#page=10) give neighborhoods of generic qubit-supported frames and of product planes under the indicated lower-copy hypothesis. Our proof uses a quadratic form on the additional local rows, its full kernel, and an induction on the essential sites.

## 2. Choosing the active set

View $p,r$ as polynomials in the coordinates of independent covectors at each qubit. They are homogeneous of degree one in each pair of variables. A site is inessential exactly when $p/r$ is independent of that pair, as one sees by expanding $p,r$ as two linear forms there. If $g=\gcd(p,r)$ and $p=g p_0,\ r=g r_0$, the factors are multihomogeneous. This follows by comparing the least and greatest degrees in each pair of variables in a product. A site used by $g$ therefore occurs in neither $p_0$ nor $r_0$. Conversely, in the reduced fraction $p_0/r_0$, independence of a site forces both polynomials to be independent of it, by cross-multiplying with a fraction omitting that site and using coprimality. Hence $g$ is a tensor factor on precisely the inessential sites. It contributes a rank-one factor in (1), absorbable into $st^*$. At least one site remains because $p,r$ are independent.

At an essential site $i$ project the array $[p,r]$ onto a local covector $\ell$. If there are other essential sites, then for a generic $\ell$ the projected array has every remaining site essential. In fact each remaining determinant polynomial is obtained by specializing one variable pair to $\ell$ in a nonzero polynomial. The exceptional $\ell$ form a proper algebraic subset. There are only finitely many sites. In particular such a projection has two independent columns.

## 3. The extra local row

Factor $C=AB^*$ into two-column matrices. At a chosen site keep two rows $A_1,A_2$ and $B_1,B_2$ and denote an additional row pair by $X,Y$. All rows are two-column matrices on the other $n-1$ sites. Put
$$
 T=A_1B_1^*+A_2 B_2^*,\qquad
 H(X,Y)=\sum_{j=1}^2\{q_{n-1}(XB_j^*)+q_{n-1}(A_jY^*)\}
                -\operatorname{Re} b_{n-1}(XY^*,T).               \tag{5}
$$
This is a Hermitian quadratic form in the stacked pair $(X,Y)$. It is continuous in the two retained row pairs. If $K$ is the retained two-by-two square of blocks of $C$ and $U$ the complementary square, direct expansion of the one-site trace gives
$$
             q_n(C)=q_n(K)+\sum_{a>2} H(A_a,B_a)+q_n(U).            \tag{6}
$$
Smaller squares here are padded with zeros. Indeed the full form is the sum of $q_{n-1}$ over the blocks minus half the form of the sum of the diagonal blocks. In local dimension three the final term is $q_{n-1}(A_3 B_3^*)/2$. In every dimension its magnitude is bounded by a constant times $(\sum_{a>2}(\|A_a\|_F^2+\|B_a\|_F^2))^2$.

**Lemma 3.** At the center (1), in a basis of the active plane at an essential site $i$, take
$$
 A_1=L\otimes s,\quad A_2=R\otimes s,\quad
 B_1=\widehat R\otimes t,\quad B_2=-\widehat L\otimes t,\qquad
                   \widehat F=J_{J\setminus\{i\}}\bar F E^T .
$$
These factors realize (1). Then $H\succeq0$ and
$$
 \ker H=\operatorname{span}_{\mathbb C}
             \{(A_1,B_1),(A_2,B_2)\}.                             \tag{7}
$$
Each of the two diagonal forms in (5) is positive definite. The lemma requires no hypothesis on the number of sites or on lower-copy positivity.

### 3.1. No spectator systems

First omit $I$ and put $P=J\setminus\{i\}$. At each of these remaining sites split the local space into its qubit and the orthogonal complement. The diagonal forms in (5) split according to the subset $S\subseteq P$ of sites outside their qubits and the outside basis indices there. Indeed a matrix from the qubit to its complement, or conversely, has zero trace, so $M_1$ fixes it. In the cross term the active part of $T$ is supported on the qubits. Outside the qubit the output of $M_1$ on such a block is $-\tfrac12$ times its trace times the identity, with zero mixed blocks. Thus the cross term couples only identical outside patterns in $X,Y$.

For slots inside their qubits, compression of $M_1$ to the qubit matrices is the orthogonal projection onto traceless matrices. Right multiplication by $E$ takes this projection to the orthogonal projection onto symmetric two-by-two tensors, since it takes the scalar line to the alternating line. The latter projection onto symmetric tensors is $3\int |z z\rangle\langle z z|\,d\mu(z)$ for a uniform unit qubit vector $z$, by unitary invariance and trace. Throughout use its covector $z^*$ as the polynomial variable. Integrate independently at remaining qubit sites, with the corresponding factors 3. For arrays $U,V$ on these sites,
$$
                     (U\widehat V^*) J=U E V^T,
$$
with the spin $J$ on just those sites. Contracting this last tensor against two identical products of covectors gives $\det(U(z),V(z))$. This calculation includes the case of no remaining qubits, with an empty integral of mass one.

For $S=\varnothing$, put $Y=\widehat Z$ and suppress $z$ in the integrand. Write $d=\det(L,R)$. The diagonal part of $H$ integrates
$$
   |\det(X,L)|^2+|\det(X,R)|^2+
   |\det(Z,L)|^2+|\det(Z,R)|^2.
$$
The cross term subtracted is the real part of $2\overline{\det(X,Z)}d$. On the open set $d\ne0$ put $X=\alpha L+\beta R,\ Z=\gamma L+\delta R$. The resulting integrand of $H$ is exactly
$$
                   |d|^2\bigl(|\alpha-\bar\delta|^2+
                                      |\beta+\bar\gamma|^2\bigr).   \tag{8}
$$
In particular the two diagonal forms are separately positive definite, since vanishing would force the corresponding array to vanish on an open set. A zero of $H$ gives $\alpha=\bar\delta,\ \beta=-\bar\gamma$ on $d\ne0$, by continuity and full support. The coefficients are rational functions of the covectors of degree zero in each variable pair, so the identities on unit covectors extend to an open set of complex covectors. A function holomorphic and antiholomorphic there is locally constant. On such a ball these coefficients are constant, and the resulting linear identities on $X,Z$ extend as polynomial identities. Thus $X=\alpha L+\beta R,\ Y=\alpha\widehat R-\beta\widehat L$ for constants $\alpha,\beta$. Conversely these choices attain equality.

Now suppose $S\ne\varnothing$ and fix its outside basis indices. Write $h=|S|$. In $X,Y$ keep only these coordinates, using $Y=\widehat Z$ on the surviving qubits. In $L,R$ leave the qubit indices $a\in\{0,1\}^S$ free. For each value of the other covectors the diagonal integrand is
$$
 D_0=\sum_a\bigl(|\det(X,L_a)|^2+|\det(X,R_a)|^2+
                      |\det(Z,L_a)|^2+|\det(Z,R_a)|^2\bigr).
$$
The spin on the traced indices only permutes the labels with signs. In the subtracted term the integral uses the real part of
$$
 (-1/2)^h\overline{\det(X,Z)}
              \sum_{a,b}(J_S^{-1})_{ba}
                   \bigl(\det(L_a,R_b)-\det(R_a,L_b)\bigr).        \tag{9}
$$
This follows by taking the trace on $S$ of
$T=(L E R^T-R E L^T)J_P^{-1}$ and multiplying on the right by $J_{P\setminus S}$.
For each matched pair $a,b$, the two-dimensional determinant identity gives
$$
 |\det(X,Z)\det(L_a,R_b)|\le
 |\det(X,L_a)\det(Z,R_b)|+|\det(X,R_b)\det(Z,L_a)|.
$$
Using $2uv\le u^2+v^2$ and summing over the signed permutation gives a bound $D_0/2$ for this part before the factor $2^{-h}$. The term with $L,R$ interchanged has the same bound. Hence $H$ integrates at least $(1-2^{-h})D_0$ on this sector. For an open set of the surviving covectors, the rows among $L_a,R_a$ span $\mathbb C^2$, since otherwise the original determinant polynomial would vanish identically. More explicitly, specialize the surviving variables at a point with one nonzero value of $d_i$ on all variables, and vary them slightly. This proves strict positivity on the outside sector and completes (7) without spectators.

### 3.2. Arbitrary spectator vectors

On the spectator space put $P_I=\bigotimes_{i\in I}(I-F_i/2)$, where $F_i$ exchanges the two replicas at site $i$. It is strictly positive. The identity
$$
            b_{|I|}(uv^*,xy^*)=\langle u\otimes y,P_I(x\otimes v)\rangle
$$
follows by expanding the swaps. Equip two copies of the spectator space with the positive metrics pulled back from $P_I$ by $u\mapsto u\otimes t$ and $v\mapsto s\otimes v$, respectively. Choose orthonormal bases $u_j,v_l$ for these metrics by a singular value decomposition of the cross pairing, so that
$$
               \langle u_j\otimes t,P_I(s\otimes v_l)\rangle
                         =\kappa_j\,\mathbf 1_{j=l}.
$$
Then $0\le\kappa_j\le1$. The value one occurs precisely once because the two image spaces meet in just the line of $s\otimes t$, by equality in Cauchy–Schwarz. The associated vectors can be taken to be $s,t$ divided by the same positive norm $\|s\otimes t\|_{P_I}$.

Expand $X=\sum X_j\otimes u_j,\ Y=\sum Y_j\otimes v_j$. Formula (5) is a sum of the previous forms with each cross term multiplied by $\kappa_j$. Indeed the two diagonal terms use the two orthonormalities, and each cross term uses the displayed pairing. Each summand is a convex combination of the no-spectator form and its strictly positive diagonal part. Only the summand at $\kappa_j=1$ can contribute to the kernel. Its common normalization restores exactly (7), proving Lemma 3.


## 4. Local positivity by projection

Prove the local assertion by induction on $|J|$, with the same spectator sites throughout. Fix any essential site $i$. Near $C_*$ factor $C=AB^*$ continuously with the prescribed factors at $C_*$. For example choose a fixed map $D$ with $B_*^*D=I_2$, put $A=CD$ and recover $B^*=(A^*A)^{-1}A^*C$. This works since $A$ has rank two nearby and its range is the range of $C$.

The local Gram matrix of the stacked row pairs $(A_j,B_j)$ has rank two at the center, with the two positive eigenvalues separated from zero. Use a common change of basis at $i$ to retain the two dominant local directions. The retained subspace varies continuously and an orthonormal basis of it may be chosen locally to agree with the center basis. Equivalently one can use the spectral projection of the one-site reduction of $AA^*+BB^*$. Each omitted stacked row is then orthogonal, with the sum of the two Frobenius inner products, to both retained stacked rows. By Lemma 3 and continuity of the compression to this moving orthogonal complement, for some $\eta>0$
$$
       \sum_{a>2} H(A_a,B_a)\ge \eta e,\qquad
          e=\sum_{a>2}(\|A_a\|_F^2+\|B_a\|_F^2).
$$
Because $e\to0$, the quartic last term of (6) costs at most $\eta e/2$ on a smaller neighborhood. Thus
$$
                         q_n(C)\ge q_n(K)+\eta e/2.                \tag{10}
$$
In dimension two at the chosen site there are no omitted rows and $e=0$. The following argument for $K$ also covers that case.

On the retained local two-by-two matrices, $M_1$ is the traceless projection. There is a finite exact decomposition
$$
                  q_n(K)=\tfrac12\sum_{(u,v)}
                 q_{n-1}((u^*\otimes I)K(v\otimes I)).             \tag{11}
$$
Use both orders of each orthonormal eigenbasis of the three Pauli matrices, with one common unitary rotation. In any one basis the matrices $uv^*,vu^*$ are orthonormal and span the traceless subspace orthogonal to its Pauli axis. The three axes are orthogonal, which proves the factor $1/2$.

For $|J|=1$, every term in (11) is nonnegative by $\mathrm{EP}_I$. For $|J|>1$ choose the common rotation generically. At the center, up to a phase, each compression is
$$
                 -F\widehat F^*\otimes st^*,\qquad
                    F=\bar u_1 L+\bar u_2 R .
$$
Indeed take $v=(-\bar u_2,\bar u_1)$. Section 2 permits one rotation for which all six frames $F$ are full rank with every remaining site essential. Each excluded set has Haar measure zero. All six center compressions are therefore nonzero examples of (1) with one fewer active site. The induction hypothesis supplies nonnegative neighborhoods of each of them. There are finitely many compressions, so they all remain nonnegative in a neighborhood of $C_*$. This avoids applying any induction hypothesis at the zero matrix. It also shows directly, by starting from the one-active-site zero and compressing, why the center has value zero.

This proves $q_n(K)\ge0$ locally. The least singular values of $A,B$ are bounded below in this neighborhood. Hence $AA^*\succeq c_0P_V,\ BB^*\succeq c_0P_W$ for some $c_0>0$. Taking the trace on the omitted directions gives $e\ge c_0D_i(V,W)$. Inequality (10) proves (3) for this site after adjusting constants for the bounded norm of $C$. Intersect the finitely many neighborhoods and average the estimates to obtain the sum over $J$.

## 5. Removing the restriction on the other plane

Fix $A=[p,r]\otimes s$ as in (1) with all sites in $J$ essential. We first check that $q_n(AB^*)$ is a positive semidefinite form in $B$ with kernel consisting exactly of $B=\widehat{[p,r]}\otimes t$ with arbitrary $t$. The hat here uses all of $J$.

Expand $B$ in a spectator basis orthonormal for the metric $v\mapsto s\otimes v$ of Section 3.2. The form is a sum over those coefficients. On each coefficient split off the outside sites as in Section 3.1, this time only on the $B$ side. With no outside sites write that coefficient as $\widehat Z$. The value is an integral of
$$
                  |\det((p(z),r(z)), Z(z))|^2
$$
with the positive factors 3. A zero forces a polynomial identity. Coprimality of $p,r$ implies $Z$ is their common polynomial multiple, and the multidegrees make this multiple constant. On an outside sector $S\ne\varnothing$ the integral instead sums the squared determinants against the rows $(p_a(z),r_a(z))$ over all active indices $a$ in $S$. These rows span the two-dimensional label space for an open set of the surviving covectors. To see this take any essential $i\in S$, specialize the other variables so its determinant is nonzero, and expand the contractions on $S\setminus\{i\}$ in coordinates. Hence every outside coefficient of a zero vanishes. This proves the kernel assertion, including arbitrary spectators.

Normalize $\|C\|_F=1$ and keep track of a plane $V$ containing the range and a plane $W$ containing the co-range, allowing limits in which $C$ has rank one. This space of triples is compact. Above $V_*=\operatorname{span}(p,r)\otimes s$, every zero has rank two by strict rank-one positivity, and the kernel assertion puts it in (1). Each such zero has the local bound from Section 4. A point of positive value has a neighborhood with a positive lower bound, and $D_i\le4$. By compactness these neighborhoods contain the entire inverse image of a neighborhood of $V_*$, with one positive constant. This proves the one-sided assertion. The rank-one estimate used here is $q_n(xy^*)\ge2^{-n}\|xy^*\|_F^2$, from $P_{[n]}\succeq2^{-n}I$.

## 6. Four copies and global lower-copy consequences

For four qutrits every example (1) is covered by Section 4, after moving its inessential sites to the spectators. There are at most three spectators. The lower-copy inputs $\mathrm{EP}_1,\mathrm{EP}_2,\mathrm{EP}_3$ follow from [Tomar's three-copy theorem](https://hexagonmath.org/2611.00464v1), by padding with product projectors when necessary. The three-copy equality classification is proved in [zeros-three.md](zeros-three.md).

If $V$ or $W$ belongs to $\mathcal P$, [one-site.md](one-site.md) gives nonnegativity and [thin-zeros.md](thin-zeros.md) puts every zero in (1). For thin $V$ or $W$, the latter note gives both assertions directly. These two families are compact, by the closed incidence conditions and compactness of the auxiliary unit vectors or planes. Apply the compactness argument of Section 5 over each family, on both sides. This proves (4). Equality forces $D=0$, so the thin-zero classification still applies. Equivalently there is a uniform positive lower bound on the second Schmidt coefficient at each single site of every unit vector of either plane of any negative example. Otherwise compactness would give a limiting plane in $\mathcal P$.

For two copies in any fixed equal local dimension, two-copy positivity follows by padding from [Tomar, Theorem 2.5](https://www.mefyi.com/papers/werner-endpoint-inequality/werner-endpoint-inequality.pdf#page=3). [Tomar, Theorem 3.2 and Corollary 3.3](https://www.mefyi.com/papers/werner-endpoint-inequality/werner-endpoint-inequality.pdf#page=5) put the range of any zero in a product of two qubit planes. Section 2 removes any common polynomial factor of its basis, and the kernel assertion of Section 5 then gives exactly (1). For three qutrits use the three-copy results just cited. All zeros in each problem have the form (1), so compactness over the entire set of triples proves
$$
       q_n(C)\ge c_n\|C\|_F^2 D(V,W)
            \ge c_n\|C\|_F^2\min_i\nu_3^{(i)}(V),                \tag{12}
$$
where $\nu_3^{(i)}(V)$ denotes the third largest eigenvalue of the one-site reduction of the rank-two projector $P_V$, zero if the dimension is two. The second inequality follows by dropping $P_W$ and retaining just the third eigenvalue in the tail. Minimizing over unit Frobenius norm matrices of range contained in the prescribed plane gives the asserted lower bound for $m_n(V)$ in this normalization. For different dimensions one may pad the smaller spaces with zeros isometrically before using the equal-dimension result.


## 7. A limitation and checks

The spectator hypothesis has a concrete role. If there were a negative matrix $D=xt^*+sy^*$ of rank two on $I$, use one new active site with two diagonal blocks
$$
              (s+\epsilon x)(t+\epsilon y)^*,\qquad
              (s-\epsilon x)(t-\epsilon y)^*,
$$
and zero elsewhere, for real $\epsilon$. This has rank two for small $\epsilon$, tends to the one-active-site zero with spectator $st^*$, and has value $2\epsilon^2 q_{|I|}(D)<0$. Indeed on two diagonal blocks the retained form is half the lower-copy form of their difference. Consequently positivity near *every* one-active-site zero at the next copy already implies spectator positivity. The proof above does not take that premise for granted at arbitrary copy count.

Run the independent numerical identities with Python and NumPy.

    python check_neighborhood.py

The check uses direct partial traces, ten seed-fixed complex configurations and nine tests of the signed contraction (9). In check_neighborhood.log each of the ten quadratic forms had two null eigenvalues at tolerance $10^{-10}$. The other eigenvalues were positive. The six-compression identity was checked on perturbed matrices and the external trace contraction was checked by a finite qubit design. These are consistency checks. Equations (5)–(11) supply the proof.
