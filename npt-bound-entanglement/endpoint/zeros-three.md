# Equality in the three-copy qutrit Werner inequality

27 December 2026. This is a computer-assisted argument. The new arithmetic input is a support test on the corrected three-copy certificate of [T. S. Tomar](https://doi.org/10.5281/zenodo.25668346). The zero family, the notation $\mathcal B_J$ and the qubit factorization argument come from [A. Mishra and A. Senthilkumar, §8, including the audit credited there](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md). They formulate the converse as Conjecture $\mathrm{ZC}_n$. The conclusion here concerns **three qutrits**. It makes no assertion of priority.

## 1. Statement

Write $H_L=\bigotimes_{i\in L}\mathbb C^3$, use the empty tensor product convention and put
$$
 q_n(C)=\sum_{S\subseteq[n]}(-1/2)^{|S|}\|\operatorname{Tr}_S C\|_F^2,\qquad
 E=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
A site of a subspace has local support equal to the span of all single-site fibers of its vectors. Call a rank-two matrix *thin* if at some site the local support of its range or of its co-range has dimension at most two.

For $\varnothing\ne J\subseteq[n]$, write $I=[n]\setminus J$. A matrix belongs to $\mathcal B_J$ if, after ordering the sites, it has the form
$$
      R_I\otimes V (p r^T-r p^T)(E^{\otimes |J|})^{-1} V^*,      \tag{1}
$$
where $R_I$ is nonzero of rank one, $V=\bigotimes_{j\in J}V_j$ for isometries $V_j:\mathbb C^2\to\mathbb C^3$, and $p,r$ are independent complex qubit tensors on $J$. Ordinary transpose in the alternating matrix is essential. Call $J$ the active sites of this representation. The two vectors of the rank-one factor are arbitrary, including entanglement between sites in $I$.

**Theorem.** For $n=3$, a nonzero complex matrix of rank at most two has $q_3(C)=0$ if and only if it belongs to some $\mathcal B_J$. In particular both nonzero singular values are equal. At a site with local rank three on the range side, the entire range must be a fixed vector on two sites tensored with a plane on the remaining site. The same conclusion holds for the co-range.

The proof uses three facts. The original certificate has strictly positive definite corrected multipliers. Certain column spaces of its untransposed tests then force an alternating tensor to vanish. Finally the vanishing alternation forces a product across a specific partition whenever one site has full local rank. The first two steps are exact finite computations.

## 2. Extracting an alternating identity

For a vector $a$ on three qutrits and an auxiliary qubit $Q$, let $\mathsf A_i$ be the orthogonal projection onto the antisymmetric representation on the three replicas at site $i$, leaving all other factors unchanged. For distinct $i,j,k$ put
$$
 D_i=\mathsf A_i(1-\mathsf A_j)(1-\mathsf A_k).
$$

**Lemma 1.** If $C\ne0$ has rank two and $q_3(C)=0$, let $a$ vectorize an orthonormal frame of its range scaled by $1/\sqrt2$. Then
$$
                          D_i a^{\otimes3}=0\quad (i=1,2,3).       \tag{2}
$$

Scale $C$ to squared Frobenius norm $1/2$. If $a$ vectorizes $A$, take $B=2C^*A$ and let $b$ vectorize $B$. Then $A^*A=I_2/2$, both vectors are unit and $C=AB^*$. Use the three moments of Tomar's verified three-copy identity. In particular $X_{31}$ is the average of the projector on $a\otimes a\otimes a\otimes b$, multiplied by $54^4$. One averages over independent unitaries on the three qutrits and the qubit, common across replicas, permutations of physical sites, and complex conjugation. The other families have words aabb and bbba. The factors $54^4$ and its reciprocal in the objective cancel. The identity has zero residual on all 4,675 permutation-word orbits. Its equality terms vanish by the norm and qubit conditions. Every Gram contribution is nonnegative.

In the 52 untransposed aaab tests the contribution is
$$
    \operatorname{Tr}(Z\,W^*J^*X_{31}J W),\qquad
    J=J_1\otimes J_2\otimes J_3\otimes J_Q .
$$
Here $W$ is the matrix specified by that test and each $J_f$ is its local integer embedding in four replicas. The zero objective forces every such contribution to vanish. The replay with strict_three.py checks $Z\succ0$ **after** exact rational correction. Thus $X_{31}JW=0$. The following argument needs no lower bound on the smallest eigenvalue.

Let $S$ symmetrize the first three replicas simultaneously on all four factors, leaving replica 4 fixed. Since the three copies of $a$ agree, $X_{31}S=X_{31}$. The image of $S J W$ is in the kernel too, as are its physical site permutations. We use $D_i$ also for its tensor product with identity on replica 4. It commutes with $S$.

For clarity, the exact inclusions checked by wedge_three.py are as follows.

* Use four qutrit local embeddings per site, labeled by $4,31,22,211$, and three qubit embeddings, labeled by $4,31,22$. The untransposed qutrit diagram vectors have explicit basis coordinates and no contractions. Multiplying their columns by the integer diagram coefficient matrix gives $J_f$. The qubit embeddings are already explicit.
* On each local embedding compute the matrices $R_f(\pi)$ representing the permutations of the first three slots. Check $J_f R_f(\pi)=P_f(\pi)J_f$ exactly for all six permutations. On each tuple of labels let $S'$ be the sum of the six simultaneous tensor products and $A'_f=\sum_\pi \operatorname{sgn}(\pi)R_f(\pi)$. Thus $S'$ and $A'_f$ represent six times the respective projections. Form $D'_i=A'_i(6-A'_j)(6-A'_k)$ with identities on other factors.
* Concatenate all columns $W$ for that tuple, including every physical site permutation bringing the labels into that order, and denote the result by $W_{\rm all}$. For every tuple the check is
$$
    \operatorname{rank}[S'W_{\rm all}\ \ S'D'_1\ \ S'D'_2\ \ S'D'_3]
                  =\operatorname{rank}(S'W_{\rm all}).             \tag{3}
$$
  Physical tuples may be sorted since the test includes every indicated permutation. Tuples with zero target are automatic. There are 24 nonzero target tuples with a sum of target ranks of 58. Every rank is over the rationals with at most 81 rows. This proves $X_{31} S D_i J=0$ for every tuple.
* On each local four-replica space, close the columns of all local embeddings under the operators $\sum_{r=1}^4 e_{uv}^{(r)}$, $u\ne v$, where $e_{uv}$ are matrix units. The integer spans have dimensions 81 and 16 respectively. These are full dimensions. The averaged $X_{31}$ commutes with every such operator, by differentiating unitary invariance and taking complex linear combinations of skew-Hermitian generators. Both $S$ and $D_i$ commute with them as well. Applying the operators independently at the four factors to the inclusions therefore gives $X_{31} S D_i=0$.

Consequently the trace against $D_i$ vanishes. Before averaging, this trace divided by $54^4$ is $\|D_i a^{\otimes3}\|^2$, since $b$ is unit. The sum over $i$ is unchanged by the average. Nonnegativity of the three summands gives (2). The same arithmetic check also passes for the 52 untransposed bbba tests. Only aaab is required here.

## 3. Geometry of three replicas

**Lemma 2.** If (2) holds and the local rank of $a$ at $i$ is three, then $a$ factors across $ij\mid kQ$ or $ik\mid jQ$.

Write $a=\sum_{\ell=0}^2 e_\ell\otimes t_\ell$ across $i$ and the remaining factors. The three $t_\ell$ are independent. Write $T$ for their span, and let $\omega=t_0\wedge t_1\wedge t_2$, interpreted as a nonzero alternating tensor in $T^{\otimes3}$. Projecting the $i$-slots of $a^{\otimes3}$ onto their alternating line shows that
$$
                 (1-\mathsf A_j)(1-\mathsf A_k)\omega=0.         \tag{4}
$$

We use a simple observation. A three-plane $L\subset\mathbb C^3\otimes U$ meeting $\ell\otimes U$ nontrivially for every line $\ell$ has the form $\mathbb C^3\otimes u$. In fact take independent $e_s\otimes u_s$ for the three coordinate lines. They span $L$. Meeting the line of $e_0+e_1+e_2$ makes all $u_s$ proportional.

Apply a linear map $P:\mathbb C^3_j\to\mathbb C^2$ to each of the $j$-slots. If the projected three-plane always loses dimension, choose $P$ with any prescribed kernel line. The observation gives $T=\mathbb C^3_j\otimes u_{kQ}$, as desired. Otherwise the projection is injective on $T$ for a dense open set of $P$, by a nonzero minor. For any such $P$, (4) shows that the projected wedge is alternating at $k$, since the $j$-alternation is killed by $P^{\otimes3}$. Thus every subsequent projection of $k$ into two dimensions annihilates the wedge. By the observation the projected plane has the form $\mathbb C^3_k\otimes u_{P,Q}$. In particular the projected $a$ has flattening rank one across $ik\mid P(j)Q$.

The two-by-two minors of that flattening vanish polynomially in $P$, hence for all $P$. Any two columns of the unprojected flattening are retained by a choice of two coordinate rows of $P$, so all its two-by-two minors vanish. This proves the other factorization and Lemma 2.

## 4. From range to operator

A nonzero dyad $x y^*$ obeys $q_n(xy^*)\ge2^{-n}\|x\|^2\|y\|^2$ by the smallest eigenvalue of $(I-F/2)^{\otimes n}$, where $F$ swaps two qutrits. Thus any nonzero zero has rank two under the hypothesis of the theorem.

If some site of the range has rank three, Lemma 2 gives a fixed vector $h$ on two sites and a two-plane $U$ on the third with range $h\otimes U$. The operator of the quadratic form in vectorized order is
$$
                   (I-|\Omega_3\rangle\langle\Omega_3|/2)^{\otimes3},
       \qquad \Omega_d=\sum_{s=1}^d e_s\otimes e_s.
$$
Compress its row factors to the range, taking conjugate coordinates on the columns. The compression on the first two sites is strictly positive by the dyad bound. On the last site take a common basis adapted to $U$. The compression to $U\otimes\mathbb C^3$ is the orthogonal projector off the line $\Omega_2$. Its kernel identifies the last-site factor of $C$ as the projector onto $U$, up to scalar. So $C=|h\rangle\langle y|\otimes\Pi_U$, which is (1) with a single active site.

If all local ranks of the range are at most two, we include the qubit argument for arbitrary co-range. It works at every copy count. Choose local bases so the row coordinates are the first two at every site. The local form is again the orthogonal projector with kernel spanned by $[I_2\ 0]$ in matrix notation. The polynomial map
$$
    D\longmapsto z^T D\binom{E z}{w},\qquad z\in\mathbb C^2,\quad w\in\mathbb C
$$
has the identical kernel on two-by-three matrices. This follows by inspecting the coefficient of $w$ and using skew symmetry of $D_0 E$, where $D_0$ consists of the first two columns. The tensor product of the maps, in disjoint variables, has the same kernel as the tensor product of the projectors, since both are injective on the tensor product of the local orthogonal complements.

Writing $C$ as a sum of two dyads, its zero condition becomes
$$
        f_1(z)g_1(z,w)+f_2(z)g_2(z,w)=0.
$$
Here the $f_s$ are the independent row polynomials and the $g_s$ the column covectors evaluated on $(E z_j,w_j)$ at each site. Each has degree one in each local group of variables. In the complex polynomial ring write $f_1=h p,\ f_2=h r$ using their greatest common divisor. Coprimality yields $g_1=r l,\ g_2=-p l$. These factors are multihomogeneous, since in each variable group lowest and highest degrees add in a product. Thus $h,l$ only use the sites $I$ where $h$ has degree one, and $p,r$ only the complementary sites $J$. Independence makes $J\ne\varnothing$. Undoing the changes of column variables gives (1), with arbitrary column covector on $I$. The same computation proves the converse, since the alternating matrix has zero quadratic polynomial. The form factors across disjoint site sets.

Finally a qubit alternating dyad difference $p r^T-r p^T$ is a nonzero multiple of $U E U^T$ for an isometry $U$ onto $\operatorname{span}(p,r)$, by writing the two vectors in an orthonormal basis. Its nonzero singular values are equal. Multiplying by the spin matrix, applying the isometries and tensoring by a dyad preserve this equality. Taking adjoints preserves $q_n$, proving the co-range conclusion as well.

## 5. Exact replay

The [companion argument](thin-zeros.md) applies this classification to restricted four-copy cases. The unrestricted four-copy question remains open.

Use Python 3 with NumPy and python-flint, and enable assertions. From the endpoint directory run

    python -B strict_three.py
    python -B wedge_three.py

The three pinned inputs are the unmodified files ep3core.py, verify_perd.py and certs/ep3_perd_d3.pkl.xz from the [Tomar release](https://doi.org/10.5281/zenodo.25668346) in the sibling release_ep3 directory, distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The driver checks their SHA-256 digests. It passes a portable thread pool to the verifier and replaces its semidefinite test with the strict version. Clearing a common positive denominator gives a real symmetric integer matrix $M$. All coefficients of $\det(xI+M)$ strictly positive are equivalent here to positive definiteness. The sign-adjusted coefficients of the characteristic polynomial are those coefficients. Testing stored dyadic approximations alone would not suffice.

The second script uses only the pinned data, explicit integer embeddings and exact FLINT rational and integer linear algebra. Its span checks make the conclusion independent of a choice of irreducible basis or an assumption about missing modules. The checked sizes are in wedge_three.log. The strict replay is in strict_three.log.

