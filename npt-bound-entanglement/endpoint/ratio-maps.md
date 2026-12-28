# Conditional tests extend the four-copy ratio interval

28 December 2026. Use the notation in [ratio.md](ratio.md). This theorem concerns qutrits at $\alpha=-1/2$.

**Theorem.** Every nonzero complex matrix of rank at most two on four qutrits satisfies
$$
     \sigma_2/\sigma_1\le 233/500\quad\Longrightarrow\quad
     q_{1/2}(C) > (59/10^6)\sigma_1^2 .
$$
There is no hypothesis on the singular vectors. The interval above $233/500$ is outside this result.

## Additional positivity

Let $\Psi_s(X)=\operatorname{Tr}(X)I-sX$ on qutrit matrices and $\Phi_s=\Psi_s^{\otimes4}$. For arbitrary vectors $u_i,v_i$ on four qutrits indexed by $i=0,1$, expansion of the tensor factors gives
$$
 \sum_{i,j}\langle u_i,\Phi_s(v_i v_j^*)u_j\rangle
       = q_s\left(\sum_i u_i v_i^*\right).
$$
Indeed the term for $S$ contracts $\operatorname{Tr}_{S^c}(v_i v_j^*)$ against $\operatorname{Tr}_{S^c}(u_j u_i^*)$, leaving precisely the cross term of $\|\operatorname{Tr}_S(\sum_i u_i v_i^*)\|_F^2$.

Consequently at $s=4979/10000$, the block matrix $[\Phi_s(v_i v_j^*)]_{ij}$ is positive semidefinite by the [previously verified four-copy bound](../verification.md) from [Tomar](https://doi.org/10.5281/zenodo.25668346). This argument needs only two distinct values of $v_i$. Repeat either value any number of times and attach an arbitrary spectator vector $w_i$ to each occurrence. The matrix with blocks
$$
          (w_i w_j^*)\otimes\Phi_s(v_i v_j^*)
$$
is still positive semidefinite by congruence. The map to the original two-block space on input $(h_i)$ sums $(w_i^*\otimes I)h_i$ separately within each group.

In [ratio.md](ratio.md) take rows with two unconjugated slots and a conjugated last slot. Choose position 0 or 2, counting from 0, to contain at most two different colors throughout the row list. The two other slots form $w_i$ in their indicated order. For position 2 the selected vector $v_i$ is conjugated. Apply $\Phi_s$ to the selected slot after the conjugation step on slot 2. Each test just proved positive remains so on averaging and compression. This is a pointwise argument before averaging. It requires no complete positivity assumption on $\Phi_s$.

## Arithmetic

The new integer files retain all 216 ordinary tests and the two-by-two multiplier at $s$. The 32 further factors have names B3 followed by a position and the index in lists_cond(position). At each site they use the last of the c=1 embeddings in frames. The integer local action after partial transpose is
$$
             X\longmapsto 10000\,I\otimes\operatorname{Tr}_{\rm pos}X-4979X ,
$$
where the identity is inserted at the selected position. As in the earlier proof, multiply by the inverse permutation Gram matrix scaled by 120. The combined common denominator is $2^{2h}(120\cdot10000)^4$. The checker uses Python integer arrays for the large tensor products and FLINT for the final contractions. The ordinary multipliers are handled as in [ratio.md](ratio.md).

| Input | Ratio | Lower bound rounded down |
|---|---:|---:|
| ratio-a.npz | $1/3$ | 0.00852993 |
| ratio-c.npz | $2/5$ | 0.00296229 |
| ratio-e.npz | $433/1000$ | 0.00243432 |
| ratio-f.npz | $233/500$ | 0.00005944 |

Use Section 1 of the earlier proof with $b=59/10^6$ and these four rows in order. The first row excludes a minimum below or equal to $b$ up to $1/3$. Each remaining gap squared is less than the preceding lower bound minus $b$. This proves the theorem.

## Replay

With assertions enabled, NumPy and python-flint, run from this directory

    python -B cover_maps.py
    python -B audit_maps.py

The first script checks the rational bounds and interpolation. The second uses the alternative orbit enumeration, acts on matrix units for the extra tests and contracts both triangles. It compares all four exact fractions with cover_maps.log. The old four-copy input has a separate replay in [verification.md](../verification.md).
