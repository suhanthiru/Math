# Three simultaneous quantitative bounds at the qutrit endpoint

For $C\ne0$ on three qutrits, of rank at most two, let $s_1\ge s_2\ge0$ be its two singular values, using a zero if necessary. A consequence of the comparison below is
$$
 q_3(C)\ \ge\ \frac{(s_1^2-s_2^2)^2}{13000(s_1^2+s_2^2)}
             \ \ge\ \frac{(s_1-s_2)^2}{13000}.                    \tag{1}
$$
Here $q_3(C)=\sum_J(-1/2)^{|J|}\|\operatorname{Tr}_J C\|_F^2$.
The proposed sharp constant for the second inequality with $q_3$ on the left is $1/8$, see [Mishra and Senthilkumar, §9](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md). We prove a weaker constant and two additional terms measuring mismatch between the frames. The argument is a comparison with disjoint groups of multipliers in [Tomar's exact three-copy certificate](https://doi.org/10.5281/zenodo.25668346).

## Simultaneous estimate

Choose $A,B$ with two columns such that
$$
  A^* A=I_2/2,\qquad \|B\|_F=1,\qquad AB^*=\frac{C}{\sqrt 2\|C\|_F}.
$$
Such a choice follows from a singular value decomposition, completing a frame in the rank-one case. Write $a,b$ for the vectorizations in $H\otimes Q$, where $H=(\mathbb C^3)^{\otimes3}$ and $Q=\mathbb C^2$. Put $\rho_L^a=\operatorname{Tr}_{L^c}|a\rangle\langle a|$ and likewise for $b$. On matrices retaining $Q$, put $\mathcal D(X)=X-(I_Q/2)\otimes\operatorname{Tr}_Q X$, arranging the factors in order. Let $F_i,F_Q$ swap the indicated tensor factors between $a$ and $b$. Define
$$
\begin{split}
 p &= 2\|\mathcal D(\rho_Q^b)\|_F^2,\\
 h &= 2\sum_{i=1}^3\|\mathcal D(\rho_{Qi}^a-\rho_{Qi}^b)\|_F^2,\\
 w &= \langle a\otimes b,(I+F_Q)\prod_{i=1}^3(I-F_i)\ a\otimes b\rangle .
\end{split}
$$
These terms are nonnegative. The comparison gives
$$
 \boxed{\quad\frac{q_3(C)}{2\|C\|_F^2}
              \ \ge\ \frac{p}{26000}+\frac{h}{17000}+\frac{w}{5000}.\quad}     \tag{2}
$$
Indeed the two eigenvalues of $\rho_Q^b$ are $s_i^2/(s_1^2+s_2^2)$. Thus $p$ is their squared difference, proving (1). Either orientation of $C$ is valid by adjoint symmetry. The bound in [alternating-bound.md](alternating-bound.md) uses some of the same multipliers as $w$, so the two estimates may be combined by taking a maximum.

## Positive forms on four replicas

We give explicit index conventions to make the factor of two in each defect reproducible. Number slots $0,1,2,3$. A bar denotes conjugation of the entire slot. On matching ordinary and conjugate registers use $E_{rs}=|\Omega\rangle\langle\Omega|$, $\Omega=\sum_j |jj\rangle$ without normalization. For a row vector of tensors $u=(u_1,\ldots,u_l)$ write $X$ for the twirl of $L|u\rangle\langle u|$, stacking the entries in a direct sum, with $L=54^4$. Use local unitaries on physical sites and $Q$, complex conjugation averaging, and permutations of the three sites. Each target below has the same trace pairing before and after twirling.

* For $p$, take $u=a\otimes a\otimes\bar b\otimes b$. The target $T$ acts by $E_{23}$ on every physical site and $2I-E_{23}$ on $Q$. Contracting each physical pair leaves $\rho_Q^b$ up to a transpose. The remaining quadratic form is twice the projection off the identity. Thus $\operatorname{Tr}(XT)=Lp$.
* For $w$, take $u=a\otimes a\otimes a\otimes b$. Use $I-F_{23}$ on every physical site and $I+F_{23}$ on $Q$. The first two slots have unit norm. Thus $\operatorname{Tr}(XT)=Lw$.
* For $h$, take the two rows $u_1=a\otimes a\otimes b\otimes\bar a,\ u_2=b\otimes b\otimes a\otimes\bar b$. Let $V$ exchange slots 0 and 2 at every register. For each $i$ use the identity at site $i$, $E_{13}$ at each other physical site and $2I-E_{13}$ at $Q$. Sum these tensor products to obtain $D$, commuting with $V$. Set
$$
                T=\begin{pmatrix}D&-DV\\-DV&D\end{pmatrix}.
$$
The surviving spectator slots of $u_1-Vu_2$ now agree. The resulting differences of reduced matrices give $\operatorname{Tr}(XT)=Lh$.

Two additional positive forms have trace pairing zero in the last case. Write $D_0$ for the product of $E_{13}$ over all physical sites and $2I-E_{13}$ on $Q$. Write $D_1$ for the product of $E_{13}$ over all four registers. Use
$$
           T_0=\begin{pmatrix}D_0&0\\0&0\end{pmatrix}
                    +\begin{pmatrix}D_1&-D_1 V\\-D_1 V&D_1\end{pmatrix}.
$$
The two squared norms vanish by $A^*A=I/2$ and $\|a\|=\|b\|$, respectively. Use $T_0=0$ in the other two comparisons.

## Integer comparison

The release stores a dyadic positive matrix $Z_t^0$ and a column embedding $W_t$ for each type, then applies an exact correction giving $Z_t$. We check $Z_t\succ (1023/1024)Z_t^0$ in every type and check $Z_t^0\succeq0$ on the types used. The three selected row lists in the previous section are disjoint. All remaining corrected multipliers are positive by the release verification, also tested here. For each selected list we show its contribution to the objective is at least $c\operatorname{Tr}(XT)/L$, with $c$ as in (2).

For completeness, in the mixed cases the local commutant is spanned by the 24 permutations partially transposed on the conjugate slot. This follows by partially transposing the invariance relation and using the ordinary unitary commutant theorem. Use the ordinary permutations for the unbarred list. For every such local operator $P$, the integer check constructs matrices $R_r(P)$ and verifies
$$
 P J_r=J_r R_r(P),\qquad \operatorname{Tr} P=\sum_r d_r\operatorname{Tr}R_r(P).
$$
The embeddings $J_r$ are built literally from the release diagrams or auxiliary qubit matrices, with a paired edge representing an unnormalized $\Omega$. The trace weights at a physical site in the one-bar case are $24,15,6,3$ on the labels $(3;1),(21;1),(2;\varnothing),(11;\varnothing)$. On $Q$ they are $5,3,1$ with the second label absent. The unbarred weights are as in [alternating-bound.md](alternating-bound.md). The checks of all 24 identities suffice by linearity. Their tensor products and direct sums apply to every block of $X$, to $T,T_0$, and to their products, which also commute with the local group.

For a tuple of labels write $J$ for the tensor product embedding on each row, $G=J^*J$, $B=J^*XJ$, and $d$ for the product of the four weights. Let $H$ represent the sum of permutations of identical first letters in each row, of order $m=2,6,2$ in the three cases. Then $H^* B H=m^2 B$ and $H^*G=GH$. Continue to write $T,T_0$ for their coordinate actions on these embeddings. Let $Y$ sum $W_t Z_t^0 W_t^*$ over all types of that row list brought to the tuple by the six permutations of sites, counting repeats. The contribution of the entire list is at least $(1023/1024)\sum\operatorname{Tr}(B Y)/6$ by site symmetry. We verify
$$
 \frac{1023L}{1024\cdot6}G H Y H^*G
                 + d\, G H T_0 H
                 \ \succeq\ c d\,G H T H .                     \tag{3}
$$
The integer comparison clears the common dyadic denominator and uses signs of characteristic polynomial coefficients for symmetric matrices. Tuples with zero right side follow automatically. Up to ordering sites there are 8, 26 and 30 nonzero right sides, respectively. Pair (3) with $G^{-1} B G^{-1}$, divide by $m^2$ and sum over **ordered** tuples. The trace formula gives $\sum d\operatorname{Tr}(B T G^{-1})=\operatorname{Tr}(XT)$ and likewise for $T_0$. Since $\operatorname{Tr}(XT_0)=0$, the claimed comparisons follow. Summing the three contributions proves (2).

## Reproduction

Use the release layout and hashes in strict_three.py, with Python, NumPy and python-flint. Run in this folder with assertions enabled.

    python -B margin_all.py
    python -B imbalance.py
    python -B covariant3.py wedge
    python -B covariant3.py corr

The integer comparisons import helpers from wedge_bound.py and wedge_three.py. Optional diagnostic mode estimates a minimum ratio in floating point and is excluded from the proof. The release is credited and pinned in [zeros-three.md](zeros-three.md). This result concerns three-site slices. It does not prove the unrestricted four-copy inequality.

## Operator consequences and sanity checks

For any two-column maps $Y,Z$ on three qutrits let $y,z$ denote their vectorizations. Put $\Psi_t(X)=(\operatorname{Tr}X)I-tX$. The crossed formula gives
$$
 q_3(YZ^*)=\langle z,(\Psi_{1/2}^{\otimes3}\otimes{\rm id})(yy^*)z\rangle .
$$
The nuclear norm of $YZ^*$ is at most $\|Y\|_F\|Z\|_F$ by polar decomposition and matrix Cauchy–Schwarz. Thus (1) and $(s_1-s_2)^2=2\|YZ^*\|_F^2-\|YZ^*\|_*^2$ give the unconditional operator bound
$$
 (\Psi_{1/2}^{\otimes3}\otimes{\rm id})(yy^*)\succeq
 \frac{I_H\otimes(2\operatorname{Tr}_{H}yy^*-\|y\|^2 I_Q)}{13000}.
$$
This lower operator can be indefinite. For $Y^*Y=I/2$ the $w$ term of (2) gives a different, positive lower operator
$$
 (\Psi_{1/2}^{\otimes3}\otimes{\rm id})(yy^*)\succeq
 \frac{1}{5000}(\Psi_1^{\otimes3}\otimes\Psi_{-1})(yy^*).
$$
Here testing on every $z$ gives exactly the displayed swap quadratic form $w$. Rescaling $z$ removes the unit-norm restriction. These bounds apply to every three-site slice of a four-copy test after the indicated normalization.

In check_defects.py the swap identities are compared against reduced density matrices and direct partial traces on 96 complex examples including one rank-one case. Another 35 examples are from the spin families at three and four copies. The largest residual in check_defects.log was below $2\cdot10^{-15}$. These are optional regression checks.

