# A mixed wedge estimate for qutrit Werner forms

28 December 2026. This gives a quantitative test on three copies, on any number of copies with at most three unrestricted sites on one side, and at a hypothetical unrestricted four-copy negative stationary point. It uses a new integer comparison against [Tomar's three-copy certificate](https://doi.org/10.5281/zenodo.25668346). That certificate and its verification code are credited and included under CC BY 4.0.

## 1. What is measured

Use $q_n(C)=\sum_{J\subseteq[n]}(-1/2)^{|J|}\|\operatorname{Tr}_JC\|_F^2$. Take arbitrary two-column arrays $A,B$ on $n$ qutrits. At a site $j$, contract $A$ with common covectors $z_\ell$ on all other sites. Denote the two resulting local columns by $u(z),v(z)$ and let $h_j(A)=u(z)\wedge v(z)$. Use the symmetric coefficient norm, with increasing exterior basis wedges orthonormal. Let $B_\beta$ denote the local columns at $j$ with the other sites and the column qubit indexed by $\beta$. Put
$$
 w_j(A)=\|h_j(A)\|_c^2,\quad
 F_j(A,B)=\sum_\beta\|h_j(A)\wedge B_\beta\|_c^2,\quad
 \rho_j(B)=\sum_\beta B_\beta B_\beta^* .
$$
The contraction in the last wedge is complex linear. A coefficient row of $h_j$ in exterior coordinates $23,31,12$ acts on $B_\beta$ without complex conjugation. Consequently
$$
             F_j(A,B)\ \ge\ w_j(A)\lambda_{\min}(\rho_j(B)).           \tag{1}
$$
The measures $\rho_j(B)$ have trace $\|B\|_F^2$.

**Theorem.** For three qutrits, with no support restriction,
$$
       5292\|A\|_{\rm op}^2 q_3(AB^*)\ \ge\ \sum_{j=1}^3 F_j(A,B).       \tag{2}
$$
Here the operator norm is for the matrix of two columns. More generally suppose $n=3+r$, and $A$ is supported on a local plane at each of $r$ specified sites. With $J$ the remaining three sites,
$$
        5292\cdot4^r\|A\|_{\rm op}^2 q_n(AB^*)\ \ge\
                                    \sum_{j\in J} F_j(A,B).          \tag{3}
$$
The $B$ factor is unrestricted. Interchange the two factors by adjunction for the opposite case. For $n=1,2$, (2) holds on the available sites with $5292/2^{3-n}$ by appending identical product unit vectors to both arrays.

## 2. Exact comparison on three copies

First suppose $A^*A=I_2/2,\ \|B\|_F=1$. Write $a,b$ for the corresponding unit vectors including their column qubit $Q$. Use slots $0,1,2,3$ of $a\otimes a\otimes a\otimes b$. Write $\mathsf A_{j,013}$ for the three-slot alternating projection and $P_{\ell,01}^+$ for the two-slot symmetric projection. Let
$$
 T_0=\sum_{j=1}^3\mathsf A_{j,013}
           \prod_{\ell\ne j}P_{\ell,01}^+ .
$$
Products here are over physical sites. In each summand, alternation at $j$ forces alternation of qubits 0 and 1 because those $a$ replicas were identical and the remaining physical pairs are symmetric. Fixing their ordered labels to 1 and 2 therefore selects half the squared norm. The exterior product of three local vectors multiplies the squared norm of their alternating projection by six. Slot 2 is a unit factor. Thus
$$
              3\langle aaab,T_0\,aaab\rangle=\sum_j F_j(A,B).
                                                                    \tag{4}
$$

The exact computation gives
$$
            q_3(AB^*)\ \ge\ \frac1{882}\langle aaab,T_0\,aaab\rangle.
                                                                    \tag{5}
$$
Here are details so the scaling and the slot choice can be checked independently. Use [the integer comparison](alternating-bound.md), equations (2)–(4) there, with $T=24T_0$ in local representation coordinates. The first multiplier check margin_three.py is unchanged. It verifies the exact certificate and retains at least $1023/1024$ of the original dyadic multipliers on the 52 untransposed aaab blocks. The second check mixed_wedge.py verifies all 24 local permutation actions and their character identities. It uses all six permutations fixing slot 3 in the simultaneous symmetrizer $H$, and the signed six fixing slot **2** in the local alternation. The local sums over the identity and $(0\,1)$ give the symmetric factors. The integer scale is $6\cdot2\cdot2=24$.

Explicitly, for a representation tuple take $G$ the product metric, $d_\lambda$ the product of local multiplicities, $Y$ the sum of embedded uncorrected dyadic multipliers over the six physical orders with multiplicity, and $L=54^4$. The comparison is
$$
 L\frac{1023}{1024\cdot 6}\,G H Y H^* G
      \ \succeq\ \frac{1}{882}\frac{d_\lambda}{24}\,G H T H .           \tag{6}
$$
Both symmetrizers on the right are essential since $T$ treats the three $a$'s differently. Each tuple with nonzero right side passes the exact integer characteristic-polynomial test after denominators are cleared. There are 20 such tuples up to ordering. The remaining cases use the checked positive semidefiniteness of the dyadic multipliers. Remove the metric congruence and pair with the twirled moments as in the cited comparison. On the moment support $H$ acts by 6 on each side, giving (5). The floating-point ratio printed with the optional diagnostic flag is unused.

By homogeneity (4)–(5) give $2646 q_3(AB^*)\ge\sum F_j(A,B)$ for this $A$ and arbitrary $B$. For general rank-two $A$, write $A=UM$ with $U^*U=I_2/2$. Apply that bound to $U,BM^*$. Since $h_j(A)=\det(M) h_j(U)$, one has
$$
 F_j(U,BM^*)\ge \frac{\sigma_{\min}(M)^2}{|\det M|^2} F_j(A,B)
                   =\frac{F_j(A,B)}{2\|A\|_{\rm op}^2}.
$$
For smaller rank $h_j(A)=0$ at every site and the rank-one sign holds. This proves (2).

## 3. Removing a restricted site

At one restricted site use a basis with $A_3=0$ and let $A_z=z_1 A_1+z_2 A_2$, $B_y=y_1B_1+y_2B_2$. Take $z$ uniform on the unit sphere in $\mathbb C^2$ and $y=(-\bar z_2,\bar z_1)$. The local qubit identity gives
$$
 q_n(AB^*)=3\mathbb E q_{n-1}(A_z B_y^*)+
                            2\mathbb E q_{n-1}(A_z B_3^*).             \tag{7}
$$
Indeed the matched part of the local form projects off the identity and the extra column contributes the sum of the two squared-block forms. This is the qubit decomposition in [thin-zeros.md](thin-zeros.md). On both terms $\|A_z\|_{\rm op}\le\|A\|_{\rm op}$.

For the first term in (7) the $F_j$ polynomial amplitudes have degrees $2,1$ in $z,\bar z$ and use the two retained rows of $B$. For any coefficient tensor on $\operatorname{Sym}^2\mathbb C^2\otimes\mathbb C^2$, evaluation on $z^{\otimes2}\otimes y$ gives mean square at least $1/12$ of its squared norm. In the orthonormal coordinates $(z_1^2,\sqrt2 z_1 z_2,z_2^2)\otimes\bar z$, integration of the relative phase leaves two scalar entries $1/12$ and two two-by-two blocks with diagonal $1/4,1/6$ in some order and off-diagonal $\sqrt2/12$. Their eigenvalues are $1/3,1/12$. The change from $\bar z$ to $y$ is unitary. For the second term the $z^{\otimes2}$ evaluation gives exactly $1/3$. Thus (7) retains at least $3/12=1/4$ on the matched portion of $F_j$, and $2/3$ on the extra column portion. Their sum with unit weights is the full $F_j$. Induction proves (3).

## 4. Consequence at an unrestricted stationary point

Suppose $C=AB^*$ has rank two on four qutrits and is stationary for $q_4(C)/p$ at $-h\le0$, with $p=\|C\|_F^2$. Scale and balance so that $A^*A=B^*B$, $\|A\|_F=\|B\|_F=1$. Thus $p\ge1/2$. At any site $i$ take a local line projection $P$, let $R=I-P$, $A'=RA,\ B'=RB$, and put
$$
              \delta=\|PA\|_F^2+\|PB\|_F^2 .
$$
For every such line with $\delta\le1/2$, the other sites satisfy
$$
        \boxed{\quad
        \sum_{j\ne i} w_j(A')\lambda_{\min}(\rho_j(B'))
              \le\sum_{j\ne i}F_j(A',B')
              \le2646\,\|A'\|_{\rm op}^2\,\delta^2 .\quad}             \tag{8}
$$
The same holds with $A,B$ interchanged.

In fact [the stationary filter identity](joint-floor.md) gives
$$
 q_4(RCR)=\tfrac12 q_3(C_{PP})-h(p-\|PC\|_F^2-\|CP\|_F^2).
$$
Here $C_{PP}$ is the single diagonal block on the removed line. The bracket is nonnegative because the two subtracted norms squared sum to at most $\delta$. The three-copy operator has norm one and $\|C_{PP}\|_F^2\le\|PA\|_F^2\|PB\|_F^2\le\delta^2/4$. Apply (3) with $r=1$. This proves (8).

The marginal in (8) is computed **after** deleting the line at $i$. Weight shared between omitted levels at two sites may disappear on this deletion. The estimate does not rule out such concentration and does not settle the four-copy endpoint.

## 5. Reproduction

Use the endpoint and release_ep3 directories in this repository with their relative paths intact. The files in release_ep3 are unmodified from the credited [Tomar release](https://doi.org/10.5281/zenodo.25668346), with license included. Use Python with assertions enabled, NumPy and python-flint. From endpoint run

    python -B margin_three.py
    python -B mixed_wedge.py
    python -B check_mixed_wedge.py

The first command replays the full three-copy certificate with the additional multiplier checks and can take several minutes. The second checks (6) against the same pinned data. The third is an independent numerical normalization control using 35 examples with one to five sites, including the Haar identity, direct alternation, gauge changes and the mixed contraction. The scripts do not require a network connection. SciPy is used only if the optional diagnostic ratio in the second command is requested. As with any pickle-based verification, use only the trusted, hash-checked release data.
