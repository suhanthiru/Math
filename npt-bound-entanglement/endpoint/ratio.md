# Four-copy qutrit endpoint with unequal singular values

28 December 2026. Computer-assisted result, with no restriction on either support plane. This addresses one range of the singular-value ratio. It leaves the region near equal singular values open.

Let $\sigma_1\ge\sigma_2$ denote the singular values, padded by zero if needed, of a nonzero matrix $C$ of rank at most two on $(\mathbb C^3)^{\otimes4}$. Write
$$
 q_t(C)=\sum_{S\subseteq[4]}(-t)^{|S|}\|\operatorname{Tr}_S C\|_F^2.
$$

**Theorem.** At the Werner endpoint $\alpha=-1/2$,
$$
        \sigma_2/\sigma_1\le87/200
             \quad\Longrightarrow\quad
        q_{1/2}(C)>\frac{23}{10^6}\,\sigma_1^2.                    \tag{1}
$$
An independent version using just the new three-replica data gives $q_{1/2}(C)>11\sigma_1^2/10^6$ up to ratio $187/500$. The extension to $87/200$ uses the [verified earlier bound](../verification.md) at $t_0=4979/10000$ from [T. S. Tomar](https://doi.org/10.5281/zenodo.25668346). The new check requires four integer arrays of Gram factors stored in separate small archives. No stationarity assumption is used.

## 1. Reduction to four values

Let $D_i=x_i y_i^*$ for $i=0,1$, where the two $x_i$ are orthonormal and the two $y_i$ are orthonormal. The singular value decomposition reduces the problem to
$$
    f(r)=q_{1/2}(D_0+rD_1)=A+2Br+Dr^2,\qquad r=\sigma_2/\sigma_1.
$$
Here $A,D\in[1/16,1]$. Indeed the dyad value equals the expectation of $(I-F/2)^{\otimes4}$ on a unit product, where $F$ swaps a pair of qutrits. The upper bound follows from the operator norm one of the vectorized form $(I-|\Omega\rangle\langle\Omega|/2)^{\otimes4}$, with $\Omega=\sum_{j=1}^3 e_j\otimes e_j$.

The four checked lower bounds are shown rounded **down**. The checker uses the full fractions in cover_ratio.log.

| Archive | $r$ | Lower bound on $f(r)$ | Additional input |
|---|---:|---:|---|
| ratio-a.npz | $1/3$ | 0.00852993 | none |
| ratio-b.npz | $187/500$ | 0.00001167 | none |
| ratio-c.npz | $2/5$ | 0.00296229 | $t_0$ |
| ratio-d.npz | $87/200$ | 0.00002338 | $t_0$ |

For $b=11/10^6$ or $23/10^6$, a value $\le b$ on $[0,1/3]$ would force an interior minimum at $r_*$, since both endpoints are larger. From $A=f(r_*)+Dr_*^2$ and $D\le1$ we obtain $r_*\ge\sqrt{1/16-b}>249/1000$. But then
$$
      f(1/3)\le b+(1/3-249/1000)^2 < 0.00852993.
$$
This is impossible. For $r=(1-u)x+uy$, $0\le u\le1$,
$$
       f(r)=(1-u)f(x)+u f(y)-D u(1-u)(y-x)^2.
$$
It suffices to have $f(x)>b+(y-x)^2$ and $f(y)>b$. For the independent version use the first two rows. For (1) use the first, third and fourth. These rational comparisons are checked by cover_ratio.py.

## 2. The three-replica variables

Use colors $0,1,2,3$ for $x_0,x_1,y_0,y_1$. Let $z_u$ be the tensor product of vectors of a three-color word $u$. The charge of $u$ is the pair consisting of the number of $y$ letters and the number of subscript-one letters. Use pairs $u,v$ of equal charge. These are preserved under the two simultaneous phase changes on all $y$'s and on all subscript-one letters.

Average the blocks $|z_u\rangle\langle z_v|$ over independent unitaries on the four physical sites, common to all letters, over physical site permutations, over conjugation, and over interchanging $x$ and $y$ while retaining their subscripts. Denote the result by $X_{uv}$. These averages preserve $f(r)$, since adjoint and entrywise conjugation preserve the form. Let $P_\pi$ be the unitary sending a tensor to the tensor with slots permuted by $\pi$, and write $P_p=\bigotimes_{j=1}^4 P_{p_j}$ in site order for $p\in S_3^4$. The variables are real numbers
$$
                       m_{uv,p}=\operatorname{Tr}(P_p X_{uv}).
$$
They all have absolute value at most one. The checker identifies those related by site permutation, simultaneous exchange of parties, transposition with $p\mapsto p^{-1}$, and independent reorderings of the ket and bra slots with the inverse permutation changes in the trace tests. When every local permutation fixes the last slot, its contribution is the inner product of the deleted color pair. This is one for equal letters and zero for distinct letters of the same party. Thus the equal-letter choice can be changed, and a zero term can be discarded. There are 426 remaining equivalence classes, including $m_{000,000,\mathrm{id}}=1$.

For $i,j=0,1$, the crossed polarization of the Werner form on $D_i,D_j$ is
$\langle x_i\otimes y_j,(I-tF)^{\otimes4}x_j\otimes y_i\rangle$.
Hence the two-by-two real symmetric matrix $Q_t$ of the averaged form uses ket $(0,j,2+i)$, bra $(0,i,2+j)$, testing the final two slots against $I-tF$ at each site. The first slot gives a factor of one. Thus $f(r)=(1,r)Q_{1/2}(1,r)^T$. In the last two checks $Q_{t_0}\succeq0$ by the earlier theorem on all linear combinations of the two dyads.

## 3. Exact positive tests

For each row word of colors, conjugate its last $c$ slots with $c=0$ or 1. Group by signed charge, with a minus for the conjugated slots. For any list of rows of this kind the Gram matrix of outer products of these vectors is positive semidefinite before averaging. Positivity persists after averaging and common local compressions. In the checker the nonconjugate slots within each word are sorted, the lists use one side of the party exchange, and lists(c) fixes their order. For $c=1$, the block for $u,v$ comes from $X_{u_0u_1v_2,v_0v_1u_2}$ by partial transpose on the third replica. For $c=0$ just use $X_{uv}$.

By unitary invariance $X_{uv}$ is in the span of the $P_p$. This is the usual permutation commutant at three replicas. The local permutation Gram matrix $G_{\pi\tau}=\operatorname{Tr}(P_\pi^*P_\tau)$ is invertible in dimension three. To expand $X$ in **transposed** permutation matrices, take coefficients $(G^{-1})^{\otimes4}m$. The code checks the integer matrix $120G^{-1}$ against $G$. At each site choose one of the three explicit integer matrices $J$ in frames(c). The local map at moment index $p$ is
$$
     \sum_\pi (120G^{-1})_{\pi p}\,
                    J^*(P_\pi^T)^{\Gamma_c}J ,
$$
where $\Gamma_c$ transposes the indicated slots. Thus the tensor product, divided by $120^4$, recovers the compressed Gram blocks. The checker groups together indices with the same sorted tuple of local permutations.

For a named test with integer factor $B$, take multiplier $BB^T/2^{2h}$ with $h$ stored as bits. These multipliers are positive semidefinite by construction. The optional B2 is such a multiplier on $Q_{t_0}$. Every other name gives $c$, a row list number and four local embedding numbers. Subtract all these pairings from the proposed objective. After the exact identifications of Section 2 the remainder is a constant plus a linear combination of unknown variables of modulus at most one. The constant minus the sum of absolute values of the remaining coefficients proves the lower bound. All factors are multiplied using FLINT integers. The small local Kronecker arrays and sums of at most 24 site permutations use signed 64-bit integers with a checked size bound. Fraction comparisons are exact.

## 4. Replay and search

Use Python 3 with NumPy and python-flint, assertions enabled, from this directory.

    python -B cover_ratio.py

This checks the four supplied three-replica multipliers, prints their digests and proves the scalar implications. For the two tests with B2, the prior $t_0$ input can be replayed from the project root with check_four.py and its pinned release data, as in [verification.md](../verification.md). The standalone version uses ratio-a.npz and ratio-b.npz only. To check individual files use, for example,

    python -B integer_ratio.py ratio-b.npz 187/500

The solver is not required for verification. Related methodological references are [Tomar's replicated Gram construction](https://hexagonmath.org/2611.00464v1) and the [Mishra–Senthilkumar letter-resolved Hermitian model](https://github.com/anshM123/werner-npt-research/tree/7d358036d24acc3bf7efa35075dff964cce25067/four-replica-notes).

## 5. Alternative arithmetic replay

Run python -B audit_ratio.py to reconstruct all four fractions with a second implementation. It enumerates permutation orbits by full group action, considers every pair of slots that match across the four local permutations for deletion, builds the local matrices by acting on the ket basis and evaluates both triangles of every Gram pairing. It matches the lower fractions in cover_ratio.log exactly. See audit_ratio.log. The two implementations share NumPy and python-flint.

