# A singular-value lower bound for three qutrit Werner copies

28 December 2026. Computer-assisted theorem with a stand-alone exact certificate.

## The inequality

For any complex matrix $C$ of rank at most two on $(\mathbb C^3)^{\otimes3}$, pad the singular values by zeros to obtain $\sigma_1\ge\sigma_2\ge0$. Then
$$
  q_3(C)=\sum_{J\subseteq[3]}(-1/2)^{|J|}\|\operatorname{Tr}_J C\|_F^2
  \ \ge\ \frac{2}{17}(\sigma_1-\sigma_2)^2.                         \tag{1}
$$
This gives $16/17$ of the proposed sharp constant at the endpoint of [Mishra and Senthilkumar's conjecture $\mathrm{TN}_3$, Section 9](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md). The conjectured constant $1/8$ cannot be increased, by testing a projector onto a product unit vector. The construction uses the four-replica approach of [Tomar](https://hexagonmath.org/2611.00464v1). The multipliers here are computed separately. The proof of (1) requires neither a lower-copy proof nor any assumption about four-copy positivity.

## Factors and symmetries

Exclude the zero matrix and scale to trace norm one. Take a singular decomposition $C=A B^*$ with columns $\sqrt{\sigma_i}u_i,\sqrt{\sigma_i}v_i$, respectively. Append the column labels as a fourth local system $Q=\mathbb C^2$. The resulting vectors $a,b$ have norm one with the same $Q$ marginal $\operatorname{diag}(\sigma_1,\sigma_2)$. For the swap $F_i$ between the two factors at subsystem $i$,
$$
 8 q_3(C)=\langle ab| F_Q\prod_{i=1}^3(2I-F_i)|ab\rangle,\qquad
 (\sigma_1-\sigma_2)^2=\langle ab|2F_Q-I|ab\rangle.
$$
Indeed the swap on $Q$ and the sites of $J$ evaluates to $\|\operatorname{Tr}_J C\|_F^2$ by contracting the two column indices. For the second identity use $2\|C\|_F^2-1$.

Use four replicas of these vectors. Average the pair by simultaneous independent local unitaries on the four systems, by permutations of the three physical sites, by exchange of the pair and by entrywise conjugation. Every transformation preserves the two quantities and equality of the $Q$ marginals. Define
$$
 X_f=\mathbb E|a^{\otimes f} b^{\otimes(4-f)}\rangle
                \langle a^{\otimes f} b^{\otimes(4-f)}|,
 \qquad f=2,3,4 .
$$
For smaller $f$, exchange the letters and reorder. Schur–Weyl duality gives an expansion of each $X_f$ in products of local slot permutations $V_{\rho}=\bigotimes_{i=1,2,3,Q} V_{\rho_i}$, $\rho_i\in S_4$. It suffices to choose real coefficients constant on the following orbits. Average any expansion over these symmetries, using reality of the moments.

* Permute the three physical sites and simultaneously invert all four local permutations for transposition.
* Act on the left and on the right independently by a common permutation of replicas preserving the letters.
* When $f=2$, conjugate all local permutations by $(0\,2)(1\,3)$ for exchange of $a,b$.

The expansion can be redundant. The checker tests each orbit directly and needs no inverse Gram matrix.

## Linear tests

For the target evaluate $8q_3-(16/17)(2\|C\|_F^2-1)$ using replicas 0 and 3 of $X_3$. Write $G_n[p,r]=\operatorname{Tr}(V_p^*V_r)$, computed by permutation matrices in local dimension $n$. The local arrays for the first term are three copies of $2G_3[e,:]-G_3[j,:]$ and $G_2[j,:]$, with $j=(0\,3)$. The second uses $G_3[e,:]$ and $2G_2[j,:]-G_2[e,:]$.

For the equalities take $f=2,3$. In $X_f$ trace the physical sites of slot 3, keeping its $Q$ system last. In $X_{f+1}$ do the same to slot $f$, moving that $Q$ system last. The two results agree. Before averaging, both have the same remaining three letters in order, and the removed letters have identical $Q$ marginals. Pair this difference with any three slot permutations on the surviving physical triples and a four-slot permutation on $Q$. The certificate uses 156 such scalar equalities. Tags use zero-based lexicographic order of $f$, a nondecreasing triple of indices in $S_3$, and an index in $S_4$. Each permutation list is lexicographic.

For the positive tests use the following nine lists of words. Capital letters mean conjugate vectors.
   
    aabb
    aaab
    aaaa
    abbB aabA
    aabB aaaA
    aaaB
    bbBB abAB aaAA
    abBB aaAB
    aaBB

For each list, stack the fourfold product vectors of the words. The average outer product is positive semidefinite. Every row pair contains the same multiset of letters on the ket and bra after moving conjugated slots to the opposite side. Thus its block is a fixed reordering of indices of $X_f$. The function rule in integer_bell.py supplies this permutation. Sorting equal letters in either order gives the same block. Exchange of the letters for $f<2$ is allowed because the distribution was averaged. The averaged matrix is real symmetric.

Apply the same product of four signed local embeddings $J$ to each word by congruence, and then a further integer matrix $W$ on the stacked coordinates. Pair the resulting Gram matrix with a real symmetric positive multiplier $H$. Equivalently pair with $W H W^T$ before the last congruence. These tests are nonnegative for arbitrary embeddings. The file labels give the word-list index and four embedding indices. Each local matrix comes from the corresponding dimension and number of capital letters. The upper triangle of word pairs suffices after doubling off-diagonal terms. The verifier evaluates all these linear tests on the local permutations, then sums over the orbits.

## Exact arithmetic

The certificate gives signed integers for all entries. With $u/v=16/17$, base $B$, common correction denominator $d>0$, initial vector $y$ and sparse correction $z$, the multiplier vector is
$$
                         \frac{vd\,y+z}{Bvd}.
$$
Hexadecimal strings allow large integers. The first 18,911 entries fill 480 symmetric matrices by lower triangles in row order. The last 156 give equality coefficients. For each $r$-dimensional multiplier $H$, the verifier takes the entrywise floor of $2^{64}H$ and subtracts $rI$. Its characteristic polynomial has strictly alternating coefficients. All roots are real by symmetry and none is nonpositive by the signs, so this integer matrix is positive definite. Each rounding error has magnitude less than one, hence the symmetric error has spectral norm below $r$. This proves $H\succ0$.

Subtract the target from the sum of all positive tests and weighted equalities, clearing the common denominator. The sums of coefficients on **every** orbit vanish exactly. By the expansion above the functional therefore vanishes on all the averaged moments. This proves (1) upon undoing the trace norm scaling. Small signed permutation products and local Gram matrices use 64-bit integers. Absolute entries are bounded by $3^4=81$ for local projected permutations and local Gram matrices, and target products are bounded by $243^3\cdot48$. All large weights, matrix products, tensor contractions with those weights and orbit reductions use arbitrary precision integers.

## Replay

Use Python with assertions enabled, NumPy and python-flint. The proof requires integer_tn.py, integer_bell.py and tn3.npz. No optimizer or network is used.

    python integer_tn.py tn3.npz

For a second arithmetic check, audit_tn.py and audit_bell.py construct permutations by digit comparisons, open both triangles and average over full symmetry groups. This tests the identities modulo 10007, 104729 and 131071.

    python audit_tn.py tn3.npz

## Operator consequence

Let $\Psi(X)=\operatorname{Tr}(X)I-X/2$, and let $\rho_b$ be the unnormalized $Q$ marginal of an arbitrary vector $b$. Then in the same factor order
$$
 (\Psi^{\otimes3}\otimes\operatorname{id}_Q)(bb^*)
 \ \succeq\ \frac{2}{17} I_{\rm physical}\otimes
                 (2\rho_b-\|b\|^2 I_Q).                             \tag{2}
$$
Test on any vector $a$, with associated column matrices $A,B$. The left side gives $q_3(AB^*)$ by the swap formula. The right side uses $2\|AB^*\|_F^2-\|A\|_F^2\|B\|_F^2$, at most $2\|AB^*\|_F^2-\|AB^*\|_1^2$ by the trace-norm product inequality. This establishes (2) with arbitrary unequal marginals. Each three-site slice in a four-copy problem is eligible. The fourth-site cross terms still require an argument.

## Certificate record

With Python 3.12, NumPy 2.5.4 and python-flint 0.9.0, the exact check passed 480 strict positivity tests and gave zero residuals on 1,477, 1,142 and 142 orbits. The copied file tn3.npz has the same SHA-256 as the candidate checked under its search name in tn_replay16.log.

    6ef7e674ea9d973a1e55723db09b49a351a5bffeebc408d4e31774c64b025ef2

All three independent modular passes returned zero in every family, see tn_mod16.log. The archive contains the data and both checkers. The numerical search and the choice of a 1,349-row correction minor do not enter either verification.
