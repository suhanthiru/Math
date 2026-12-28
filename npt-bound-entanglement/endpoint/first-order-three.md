# Sharp first-order inequality on three qutrits

28 December 2026. Computer-assisted result for unrestricted complex matrices of rank at most two.

## Claim and scope

For $C$ on $n$ qutrits set $p=\|C\|_F^2$, $N=\|C\|_1^2$ with the nuclear norm, $H=|\operatorname{Tr}C|^2$, $s_J=\|\operatorname{Tr}_J C\|_F^2$, and $S_j=\sum_{|J|=j}s_J$. On **three qutrits**,
$$
                    2 S_1\ \le\ 4p+N+H.                    \tag{1}
$$
This is the three-qutrit case of [Mishra and Senthilkumar, (9.4′)](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1425-L1440). Their [first-order paper](https://github.com/anshM123/werner-npt-research/tree/7d358036d24acc3bf7efa35075dff964cce25067/first-order-bound) gives this refinement for normal matrices. Here there is no assumption on the relation of the two singular planes. Smaller local dimensions follow by zero padding.

For comparison the rank-free result gives $2 S_1\le4p+2N$. The improvement in its right-hand side is $N-H$. The improvement over $6p+H$ is $2p-N=(\sigma_1-\sigma_2)^2$. The inequality is sharp. For $C=D\otimes P\otimes P'$ with $D\ge0$ of rank at most two and $P,P'$ rank-one projectors, $S_1=N+2p$, $H=N$. For two orthogonal product vectors $u,v$ orthogonal locally on at least two sites, $C=r uu^*-s vv^*$ for $r,s\ge0$ has $S_1=3p$ and $N+H=2p$.

A family permitting nonnormal equality takes $C=P_2\otimes xy^*$ with a rank-two projector on site one, and $x,y$ unit vectors on the other two sites. With $F_2,F_3$ the swaps on their two copies, the slack of (1) is exactly
$$
       4\langle xy|(I-F_2)(I-F_3)|xy\rangle .
$$
Indeed $p=2,\ N=4,\ H=4|\langle x,y\rangle|^2$, and $S_1=4+2\langle xy|F_2+F_3|xy\rangle$. For example $x=(|00\rangle+|11\rangle)/\sqrt2,\ y=(|00\rangle-|11\rangle)/\sqrt2$ gives zero slack. These examples do not assert a classification.

## Certificate proof

The four-replica construction follows the setup of [Tomar](https://hexagonmath.org/2611.00464v1). The attached [trace-bound.md](trace-bound.md) describes the common word lists, orbit conventions, equality tags, and congruence tests in detail. The target and all multipliers for (1) are separate.

Exclude $C=0$, divide by $\|C\|_1$, and use an SVD $C=AB^*$ with $A^*A=B^*B=\operatorname{diag}(\sigma_1,\sigma_2)$. Write $a,b$ for the unit vectors formed from their columns with qubit label $Q$. Then
$$
 s_J=\langle ab|F_Q\prod_{i\in J}F_i|ab\rangle,\qquad N=1.
$$
This follows by contracting the two column labels. Average over simultaneous local unitaries including the label, site permutations, letter exchange, and conjugation. This leaves the target fixed. Let $X_f$ be the averaged projector on $a^{\otimes f}b^{\otimes(4-f)}$, $f=2,3,4$. Schur–Weyl duality expresses the averages by products of local four-slot permutations. Real coefficients constant on the orbits in [trace-bound.md](trace-bound.md) suffice by averaging an expansion. Linear independence is unnecessary.

Let $G_d[e]$ and $G_d[j]$ be the identity and swap rows of the permutation Gram matrix in dimension $d$, for $j=(0\,3)$. In $X_3$, write $D=G_3[e]$, $T=G_3[j]$, $E=G_2[e]$, $U=G_2[j]$. The row for the slack $4p+N+H-2S_1$ on the ungrouped permutation products is
$$
 D^{\otimes3}\otimes(4U+E)+T^{\otimes3}\otimes U
 -2(T\otimes D\otimes D+D\otimes T\otimes D+D\otimes D\otimes T)\otimes U .
$$
The other two families have zero target rows. The integer verifier subtracts this row.

Each of the nine word lists in [trace-bound.md](trace-bound.md) gives a positive matrix by stacking product vectors and averaging their outer product. Uppercase denotes conjugation. The ket and bra counts agree after crossing the conjugate factors, so each block is a reordering of one $X_f$, including the letter-exchanged cases. Compress by the stored tensor products of integer columns followed by $W$, then take a trace against the corresponding positive multiplier. The 156 equalities compare two deletions of physical slots keeping the qubit. The deleted slots have identical qubit marginals.

In [first3.npz](first3.npz) the scale factors $u,v$ both equal one. The integer numerator vector is $d\,y+z$ with stored base $B=2^{72}$, denominator $Bd$, and a sparse correction $z$. The first 32,102 entries are lower triangles of 615 symmetric multiplier matrices, followed by the equality coefficients. To prove strict positivity of each size-$r$ multiplier $M$, the verifier tests the integer matrix $\lfloor 2^{64}M\rfloor-r I$. Its characteristic polynomial has strictly alternating coefficients, excluding every nonpositive eigenvalue by symmetry and the signs. The entrywise flooring error is symmetric with norm below $r$, proving $M\succ0$.

The sum of these positive tests and weighted equalities, minus the target, has zero coefficients after summing each orbit. The test uses integer arithmetic, with arbitrary precision for the multipliers and their contractions. The local Gram entries have absolute value at most 81 on a qutrit and 16 on the label. Even the first target product has entries bounded by $81^3\cdot80$. The common permutation and embedding bounds are those in [trace-bound.md](trace-bound.md). This establishes the identity on the averaged moments. Undoing the scaling proves (1).

## Application to four copies

Write $\rho_T(b)$ for an unnormalized marginal of $bb^*$, tensored with identities on the remaining systems. For every $b$ on three qutrits and a qubit, (1) implies
$$
          2\sum_{j=1}^3\rho_{jQ}(b)
            \ \preceq\ 4\rho_Q(b)+\|b\|^2 I+bb^*.               \tag{2}
$$
Test on any $a$ and use (1) on $AB^*$, since $\|AB^*\|_1^2\le\|a\|^2\|b\|^2$. The converse follows with the SVD choice. There is no balance requirement in (2).

For four qutrits use the SVD factors without rescaling and put $R_i=\operatorname{Tr}(\rho_i(a)\rho_i(b))$ using the reduced three-dimensional matrices alone. For every $-1/3\le\beta\le1$,
$$
   16p+4N+S_3-6S_1+
   \beta\left(4S_1+\sum_i R_i+4H-4S_2\right)\ \ge\ 0.          \tag{3}
$$
To see this, contract site $i$ of $a,b$ with unit vectors $x,y$ rotated by the same Haar unitary. The averaged product of their two projectors is $(I+\beta F_i)/(9+3\beta)$, as follows from its trace and its swap trace $|\langle x,y\rangle|^2=(1+3\beta)/(3+\beta)$. In (2) multiply the resulting scalar test by $9+3\beta$. For every $J$ excluding $i$, the swapped term gives $s_J+\beta s_{J\cup\{i\}}$, and the identity gives $N+\beta R_i$. Summation over $i$ gives (3). The two endpoint tests in $\beta$ suffice. These are necessary bounds on any four-copy counterexample. The endpoint $q_4(1/2,C)\ge0$ remains a separate problem.

## Reproduction

Run Python 3 with assertions enabled, NumPy and python-flint in the unzipped folder.

    python -B verify_first.py first3.npz
    python -B audit_first.py first3.npz

The first command is the complete proof check. The second reconstructs the identity modulo three primes by digit comparisons, opening both triangles and using a different placement of the one-site target before averaging. No numerical search, solver or network is required.

The exact replay [first_replay.log](first_replay.log) returned zero on the 1,477, 1,142 and 142 orbits, respectively. All 615 tests were strictly positive with the given multipliers. The common denominator has 3,351 bits. [first_mod.log](first_mod.log) records zero in all families for all three modular tests. The SHA-256 of the checked data file is

    f75e9b062d8804ed45c3e509c729361471d3cfcdf429db889c4e810c00ccbdc2

For a separate check of the four-copy slicing conventions, run `python -B check_first_slice.py`. It reconstructs both coefficients of (3) on four complex integer examples by polarization and verifies the nonnormal equality example. This diagnostic is independent of the proof of (1).
