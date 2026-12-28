# A quantitative alternating bound at three copies

This uses the notation, certificate and normalization in [zeros-three.md](zeros-three.md). For an orthonormal frame $U$ of the range of a rank-two $C$, put $a=\operatorname{vec}(U/\sqrt2)$, and set
$$
      d(a)=\sum_{i=1}^3\|D_i a^{\otimes3}\|^2,
      \qquad D_i=\mathsf A_i(1-\mathsf A_j)(1-\mathsf A_k).
$$
This value is independent of the frame by qubit invariance. The three terms are orthogonal projection weights. If $a'$ is the analogous vector for the co-range, the estimate is
$$
             q_3(C)\ \ge\ \frac{\|C\|_F^2}{2150}
                        \max\{d(a),d(a')\}.                        \tag{1}
$$
The test is useful when there is local rank three. It can vanish for operators of strictly positive value. The geometric argument of Lemma 2 in zeros-three.md shows what a vanishing right side requires.

## Integer comparison

Work first with $\|C\|_F^2=1/2$ and $X=X_{31}$ of trace $L=54^4$. In the original notation of the Tomar release let $Z_t^0$ denote a dyadic multiplier as stored and $Z_t$ the corresponding multiplier after the rational correction. The checker margin_three.py uses the same exact identity, but requires
$$
          Z_t\succ(1023/1024)Z_t^0
$$
on each of the 52 untransposed aaab blocks, with $Z_t\succ0$ on every remaining block. In wedge_bound.py we check $Z_t^0\succeq0$ on the selected blocks. Discarding all other contributions leaves
$$
 q_3(C)\ \ge\ \frac{1023}{1024}
         \sum_{t}\operatorname{Tr}(J_t^*XJ_t\,W_t Z_t^0 W_t^*).   \tag{2}
$$

Here are details of a second check of the support implication, now with a weight. On each local embedding $J_r$ the checker constructs the exact representation matrices of **all** 24 permutations, with $P(\pi)J_r=J_r R_r(\pi)$, and checks
$$
           \operatorname{Tr}P(\pi)=\sum_r d_r\operatorname{Tr}R_r(\pi).
$$
In order $4,31,22,211$ the integers $d_r$ are $15,15,6,3$ for qutrits, and $5,3,1$ on the first three labels for qubits. The permutation convention in the code permutes the tensor axes directly. The same convention holds on both sides, so all products are consistent.

For a tuple of labels $\lambda$ let $J,G=J^*J,d_\lambda$ be the tensor product embeddings, their Gram matrix and the product of the integers $d_r$. Write $B=J^*XJ$. Let $H$ represent six times the simultaneous symmetrizer of the three identical letters on the tuple, so $H^*BH=36B$. Let $T$ represent $216\sum_i D_i$. Then
$$
 \operatorname{Tr}\big(X\sum_i D_i\big)=
      \sum_\lambda \frac{d_\lambda}{216}\operatorname{Tr}(B T G^{-1}).
                                                                    \tag{3}
$$
In fact $X$ is a linear combination of tensor products of local permutations by unitary invariance. On each tuple $XJ=J G^{-1}B$. The local trace identities multiply over tensor products and extend by linearity, including after multiplication by the projections. This proves (3).

Average the right side of (2) over permutations of physical sites. The value is unchanged by symmetry of $X$. For an ordered tuple let $Y$ be the sum of all $W_t Z_t^0 W_t^*$ brought to this tuple by a site permutation, counting multiplicities. This is six times the contribution matrix after averaging. The checker verifies the following matrix inequality for each tuple, with $c=1/4300$:
$$
 L\frac{1023}{1024\cdot6}\,G H Y H^* G
               \ \succeq\ \frac{c d_\lambda}{216}\, G H T H .       \tag{4}
$$
It suffices to take the physical labels sorted, since the sum is invariant under permuting them. When $HT=0$ the test follows directly from positive semidefiniteness of the dyadic multipliers. The other 24 tests use integer characteristic polynomials after clearing denominators. Since $H^*G=G H$, removing the congruence by $G$, pairing with $B$ and dividing by 36 proves that $L$ times the right side of (2) is at least $c$ times (3). The left side of (3) equals $L d(a)$. This gives $q_3(C)\ge d(a)/4300$ in this normalization. Scaling and applying the same argument to $C^*$ prove (1).

## Application to arbitrary column maps

For any $A,B$ with two columns, $a_0=\operatorname{vec} A$, $\|A\|_F=1$, the estimate implies
$$
            q_3(A B^*)\ge \frac{d(a_0)}{17200}\,\|A B^*\|_F^2.     \tag{5}
$$
For rank two write $A=UM$ with $U$ isometric. Passing from $a$ to $a_0$ acts only on the qubit by $\sqrt2 M^T$, of norm at most $\sqrt2$. Its tensor cube commutes with the projections, so $d(a_0)\le8d(a)$. For rank one use $d(a_0)\le1$ and strict dyad positivity. Equivalently, if $\Psi(Y)=\operatorname{Tr}(Y)I-Y/2$, inequality (5) gives the positive semidefinite bound
$$
 (\Psi^{\otimes3}\otimes\mathrm{id}_Q)(a_0 a_0^*)\succeq
          \frac{d(a_0)}{17200}\,I\otimes \operatorname{Tr}_{H_3}(a_0 a_0^*).
$$
The operator follows by testing on all vectorizations of $B$.

## Reproduction

Use the same release files as [zeros-three.md](zeros-three.md), NumPy and python-flint. Run the commands in the endpoint directory with assertions enabled. No diagnostic eigenvalue calculations are needed.

    python -B margin_three.py
    python -B wedge_bound.py

A separate optional mode in wedge_bound.py estimates the constant with SciPy. All numerical estimates in that mode are omitted from the exact tests. The proof uses only the rational comparison (4).
