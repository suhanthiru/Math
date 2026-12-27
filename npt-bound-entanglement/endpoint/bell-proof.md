# A certified spectral bound for three Werner copies and its four-copy consequence

Research note, 27 December 2026. This is a computer-assisted proof with an integer certificate. Independent verification is invited.

## 1. Result

For $1\le m\le3$, let $U,V:\mathbb C^2\to(\mathbb C^3)^{\otimes m}$ have orthonormal columns. Use the convention $P=(I-F/2)^{\otimes m}$ with $F$ the swap of a pair of qutrits. Define
$$
 N_0=(U\otimes V)^*P(U\otimes V),\quad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}^{\otimes2}.
$$
Let $p_1\le p_2\le p_3\le p_4$ be the positive square roots of the eigenvalues of $N_0J\overline N_0 J$.

**Theorem 1.** For every such pair of complex planes,
$$
                             p_2<3p_1.                           \tag{A}
$$
Equivalently the norm ratio in [the analytic note, equation (7)](bell-projection.md) is strictly below 2 before squaring. This arithmetic theorem is independent of the lower-copy endpoint theorem.

**Corollary 2.** At the qutrit Werner endpoint $\alpha=-1/2$, write
$$
 {\cal M}=(\mathrm{id}-\tfrac12\operatorname{Tr}(\cdot)I)^{\otimes4},
 \qquad q_4(C)=\langle C,{\cal M}C\rangle_F .
$$
If $C=D+R$ with $D,R$ of rank at most one and $\operatorname{Tr}_iD=0$ at some single site $i$, then $q_4(C)\ge0$. The two dyads may be nonorthogonal. There is no restriction on $R$. For $D=uv^*$, the trace condition is equivalent to orthogonality of the local supports of $u,v$ at $i$, by flattening at that site. Enlarge the supports to a line and its orthogonal plane in either order. The analytic proof in [bell-projection.md](bell-projection.md) applies by (A) and the verified [three-copy theorem](../verification.md). Cases with a zero dyad follow directly by rank-one positivity.

This result allows arbitrary three-site entanglement in the slices of both dyads. It does not establish the existence of the required decomposition for a general rank-two matrix. The unrestricted four-copy question remains open here.

## 2. Contradiction setup

Suppose $p_2\ge3p_1$. As in the elementary normal-form argument in Section 1 of [bell-projection.md](bell-projection.md), local determinant-one changes of frames put the compression in a form with scalar reductions and eigenvalues $p_i$. It is fixed under the spin flip and is real in a quaternion basis. Any unit real vector in that basis is maximally entangled, since its two-by-two matrix has squared Frobenius norm one and determinant $1/2$. Choose local unitaries so that a least eigenvector becomes the singlet $\eta/\sqrt 2$, $\eta=(0,1,-1,0)^T$. Rescale the two frames separately to have squared Frobenius norm one. These rescalings preserve all homogeneous conditions below.

Write $a,b\in(\mathbb C^3)^{\otimes m}\otimes\mathbb C^2$ for the unit vectors obtained by appending the column labels to the frame vectors. Let $W=2I-F$ and define on the two column labels
$$
 T=\operatorname{Tr}_{\rm physical}
     [(W^{\otimes m}\otimes I)|a b\rangle\langle a b|].
$$
This equals the transpose of the normalized compression times $2^m$. Its two reductions are scalar. Its singlet value $s=\eta^*T\eta/2$ is a least eigenvalue, and the restriction of $T$ to the orthogonal triplet is at least $3s I$. Define
$$
 L=\begin{pmatrix}1&0&0&0\\0&1&1&0\\0&0&0&1\end{pmatrix},\qquad
 {\cal H}(T)=2LTL^* -3(\eta^*T\eta)LL^* .
$$
Thus ${\cal H}(T)\succeq0$.

These conclusions hold after interchanging $a,b$, complex conjugation, simultaneous changes of basis by an independent unitary at each site and the shared two-dimensional label, and permutations of physical sites. Indeed the singlet line and triplet space are invariant under a shared label unitary, and interchange just swaps the labels in $T$. Average over all these operations with independent Haar measures on the unitary groups and uniform measures for the finite choices.

## 3. Four-replica identities

Write $X_f$ for the average of the rank-one projector on $a^{\otimes f}\otimes b^{\otimes (4-f)}$, $f=2,3,4$. Each has trace one. We use the following operations on these moments. The general use of Gram matrices of conjugated slots follows [Tomar, Sections 3 and 8](https://hexagonmath.org/pdf/2611.00464v1). Here the normal-form equations and the triplet tests are added for (A).

1. For each row word $u$, read a capital as the conjugate vector. For a list of such words the matrix of blocks $|u\rangle\langle v|$ is PSD before and after averaging. In the lists used by the checker, all words have their conjugated slots in the same positions and the same signed count of each letter. An entry therefore comes from an $X_f$ by exchanging row and column indices on conjugated slots and sorting the resulting ket and bra letters separately. If $f<2$ interchange the letter names first. In the checker this is rule(u,v). Compress each physical and label factor in a block by any real matrix $J_\ell$ with the same choices for every row. Such compressions preserve positivity. GROUPS in integer_bell.py gives all the row lists used.
2. For $f=2,3$, delete the last slot of $X_f$ or the first slot of $X_{f+1}$. Both give the same moment by the unit norms. Test the difference against products of arbitrary permutations of the three remaining slots, one at each site and at the label. These are the marginal equations.
3. For two spectator letters use each row list $(aa),(ab),(aA,bB),(aB)$. Prepend $ab$ to each word and form the same blocks as in step 1. On the first two physical slots contract against $W$ at every site. On the two remaining physical slots contract at each site against either $I+F,I-F$ for like signs, or $\Phi,3I-\Phi$ for opposite signs, with $\Phi=|\Omega\rangle\langle\Omega|$, $\Omega=\sum_{i=0}^2|ii\rangle$. Each is PSD. On a true pair before averaging, the resulting matrix on the four labels and the row indices is $T\otimes B$, where $B$ is PSD by the spectator Gram construction and contraction against positive operators. Thus the traceless parts of the two partial traces of $T$ give zero when tensored with each spectator entry. The checker takes both off-diagonal entries and the difference of diagonal entries of each trace. Also ${\cal H}(T)\otimes B$ is PSD.
4. With $ab$ as the spectator word and $W$ on its physical factors, the same procedure before averaging gives $T\otimes T$. Use the same partial-trace equations on the first factor and positivity of ${\cal H}(T)\otimes{\cal H}(T)$.

Every assertion above is linear in the four-replica data after carrying out the indicated products before averaging. In particular the last test uses the average of the tensor square. Contraction against the same physical tests for all row pairs is essential in step 3. The checker uses the first $j$ sites for one choice and all other sites for the other choice. Site symmetry makes each such placement equivalent to its average.

## 4. What the exact checker bounds

For a local dimension $n$ let $V_p$ be permutation of the four slots by $p\in S_4$. Write $G_n[p,q]=\operatorname{Tr}(V_p^* V_q)=n^{\#\mathrm{cycles}(p^{-1}q)}$. For a full word $\rho\in S_4^{m+1}$ let $V_\rho$ denote its tensor product of permutations. By Schur–Weyl duality at the individual sites, the real averaged $X_f$ have expansions $\sum_\rho h_f[\rho] V_\rho$. Choose the minimum Euclidean norm coefficients. The Gram matrix is $G=G_3^{\otimes m}\otimes G_2$. The coefficients belong to $\operatorname{im}G$. They are constant under site permutations, independent left and right permutations preserving the letters, simultaneous inversion of every local permutation, and, when $f=2$, simultaneous conjugation by the exchange of the two pairs. Each symmetry preserves Euclidean norm and implements a symmetry of $X_f$. Uniqueness of the minimum norm coefficients proves the assertion.

Let $R$ be the sum of $\operatorname{Tr}X_3$, all stored PSD tests paired with their PSD multipliers, and arbitrary stored linear combinations of the equality tests. Every physical pair satisfying the contradiction setup has $R\ge1$. The checker expands the linear functional literally on the $V_\rho$ for each family, obtaining coefficient arrays $c_f$ with $R=\sum_f c_f^T h_f$. It averages $c_f$ over precisely the symmetries just listed, leaving this value unchanged. Denote the resulting vectors by $\bar c_f$. Then
$$
 |R|\le \sum_f\sqrt{\bar c_f^T G^+ \bar c_f}\sqrt{h_f^T G h_f}
 \le \sum_f\sqrt{\bar c_f^T G^+ \bar c_f}.                       \tag{B}
$$
Here $G^+$ is the Moore–Penrose inverse. The first inequality is Cauchy–Schwarz on $\operatorname{im}G$. The second uses $\|X_f\|_F\le1$ for a density matrix. The verifier checks the Penrose identities for the local inverses and applies their tensor product. No lower eigenvalue tolerance or floating-point estimate enters (B).

The integer files use a common square-root denominator $2^{40}$. Each G or L array is an integer factor $B_i$ for a multiplier $B_i B_i^T/2^{80}$. J arrays are arbitrary signed local embeddings. Both equality lists store decimal representations of signed integers divided by $2^{80}$. No positivity check on eigendecompositions is necessary. The ordinary row-pair calculation doubles the off-diagonal terms because the averaged moment is real and symmetric after exchanging the two row labels and transposing. Tensor ordering, sign handling and coefficients for the three kinds of tests are explicit in rule, gram_test, eq_normal, smallmap and equations.

The local machine integer calculations involve only dimensions $2,3$, with signed embeddings bounded by one. A projected permutation entry is at most $3^4=81$ in absolute value. The two physical matrices in a contraction have entries bounded by 3, with at most $9^4$ summands. Each triplet map has entries bounded by 8, with at most $4^4$ terms in the product contraction. The local pseudoinverse numerators are bounded by 183 with denominators 8640 and 2880. All larger products, including factors squared, tensor transforms, signed reductions, orbit sums and final comparisons, use unbounded FLINT or Python integers. Integer square roots round each upper bound upward in units of $10^{-12}$.

## 5. Replay

Run Python 3 with assertions enabled and NumPy and python-flint installed. The checker needs no SDP solver, input from another directory or network. The three-site calculation alone also implies the two-site and one-site results by padding both frames with fixed product spectators. A second certificate gives a lower-dimensional control.

    python integer_bell.py bell2.npz
    python integer_bell.py bell3.npz

| Active sites | Upper bound in (B) | SHA-256 of the integer data |
|---|---:|---|
| 2 | 0.007585377001 | 697ab0b883bbb97f837a30a2c0de6a4de8e1b87c07ff89a1428d94cf369bd343 |
| 3 | 0.230212197386 | 43e22bedf3777cc2056e7c440c4c20e1bcbab5e0aa780a7ac0d63b8285a56cca |

Both bounds contradict $R\ge1$. This proves (A) and completes the computer-assisted step. The individual squared norms and integer comparison results are in bell2.json and bell3.json. The calculations used Python 3.12, NumPy 2.5.4 and python-flint 0.9.0.
