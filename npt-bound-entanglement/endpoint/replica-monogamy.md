# Local swap constraints and quantitative detection of two-planes

28 December 2026. This note gives a lower bound for the three-replica criterion of [conditional-planes.md](conditional-planes.md). Its coefficient now decreases only exponentially up to a polynomial. The argument works directly on vectors and uses no Werner endpoint assumption. A separate application to the five-copy problem appears in §6.

## 1. Main estimates

Let $V$ be a complex two-plane on $n$ qutrits with orthonormal basis $u,v$. Set $A=[u,v]/\sqrt2$, and append a column qubit $Q$ to obtain the unit vector $a$. At a site $i$, write
$$
 \rho_i=\operatorname{Tr}_{\ne i} P_V/2,\qquad t_i=\lambda_{\min}\rho_i .
$$
For three replicas let $\mathsf A_i,\mathsf S_i$ project onto the alternating and symmetric subspaces at site $i$. Define
$$
 R_{ij}=\left\|\mathsf A_i(I-\mathsf A_j)\prod_{\ell\ne i,j}\mathsf S_\ell\,a^{\otimes3}\right\|^2,
 \qquad R(V)=\sum_{i\ne j}R_{ij}.
$$
For the two-replica test let $P_i^\pm=(I\pm F_i)/2$, with $F_i$ swap. Put $\psi=(u\otimes v-v\otimes u)/\sqrt2$. For every $n\ge2$,
$$
 \begin{split}
 \sum_i\left\|P_i^-\prod_{\ell\ne i} P_\ell^+\psi\right\|^2 &\ge 2^{2-n},\\
 R(V)&\ge \frac{2b_{n-1}}{3\cdot2^n}\min_i t_i .                         \tag{1}
 \end{split}
$$
The first bound holds for arbitrary finite local dimensions. Use the rational coefficients
$$
 b_1=1,\qquad b_m=\frac{b_{m-1}}{m-1}
     \max\left\{\frac{5m}{138},\ 1-3(2/3)^m,\ \frac{m-6}{3}\right\}
                     \qquad (m\ge2).                                     \tag{2}
$$
For $m\ge9$ the last entry wins, so the coefficient of $\min_i t_i$ is of order $6^{-n}n^{-5}$. For example at four copies it is $5/29808$, with the trace-one convention here.

## 2. A qubit and many local reductions

The only external spectral input we use is the star bound in [Johnson and Viola, Theorems III.7–III.8](https://arxiv.org/pdf/1305.1342#page=11). On a central $d$-level system and any number of $d$-level leaves, with $\Phi=|\Omega_d\rangle\langle\Omega_d|$ unnormalized, it gives
$$
                 \sum_j F_{0j}\succeq -(d-1)I,\qquad
                 \sum_j(\Phi_{0j}-I)\preceq (d-1)I.                       \tag{3}
$$
Indeed average any test state over leaf permutations and simultaneous unitaries, using conjugate unitaries on the leaves for the second test. The expectations of the sums are unchanged and the corresponding two-body state has the symmetric extension required there. Both inequalities work also when different leaves have local filters with a success flag. Measure the flags and apply (3) on the surviving leaves on each branch before averaging. This bounds the sum of the unnormalized contributions of the successful filters. The failures make zero contribution.

Suppose a state on a qubit $Q$ and arbitrary finite subsystems has $\rho_Q=I/2$. The following **purity inequality** holds, writing $x_+=\max(x,0)$:
$$
         \sum_j \big(\operatorname{Tr}\rho_{Qj}^2-
                         \operatorname{Tr}\rho_j^2\big)_+\le\tfrac12 .      \tag{4}
$$
To prove it, fix a leaf. In an eigenbasis of its state, write $\rho_{Qj}=[D_{kl}]_{k,l}$ in two-by-two blocks with $\operatorname{Tr}D_{kl}=p_k\delta_{kl}$, $p_1$ largest. Choose $L=\operatorname{diag}(\ell_k)$. If $p_1\le1/2$ take $L=I$. Otherwise put
$$
            \ell_1=(2p_1)^{-1/2},\qquad \ell_k=(2p_1)^{1/2}\quad(k>1).
$$
Then $2L\rho_j L\preceq I$, since $4p_1(1-p_1)\le1$. There is a trace-nonincreasing completely positive map from the leaf to a qubit, with dual $\mathcal D^*$ specified by
$$
       (\mathrm{id}\otimes\mathcal D^*)(\Phi_2/2)
                  =(I\otimes L)\rho_{Qj}(I\otimes L).
$$
This is its positive Choi matrix up to the factor two, and $\mathcal D^*(I)=2L\rho_j L$. The unnormalized gain for $(\Phi_2-I)/2$ on this success branch is
$$
 G=\sum_{k\ne l}\ell_k\ell_l\|D_{kl}\|_F^2-2\sum_k\ell_k^2\det D_{kk}.
$$
For $L=I$ it equals the purity difference in (4). For $p_1>1/2$ the off-diagonal sum can only increase. The diagonal contribution can only increase as well, since for $Z=\sum_{k>1}D_{kk}=I/2-D_{11}$,
$$
 \det D_{11}=\det Z+(2p_1-1)/4\ \ge\ 2p_1\det Z\
                                    \ge 2p_1\sum_{k>1}\det D_{kk}.
$$
The first inequality uses $\det Z\le1/4$. The second follows by expanding the determinant of a sum of positive two-by-two matrices, whose mixed terms are nonnegative. Apply the filters simultaneously just on leaves with positive purity difference. The second inequality of (3) with $d=2$ proves (4). A Bell pair with one leaf attains equality.

## 3. Two replicas

For the state $a$, (4) gives
$$
 \sum_i\langle\psi,P_i^+\psi\rangle
   =\frac n2-\sum_i\big(\operatorname{Tr}\rho_{Qi}^2-\operatorname{Tr}\rho_i^2\big)
   \ \ge\ \frac{n-1}2 .                                                   \tag{5}
$$
In fact the expectation of $F_i$ on $\psi$ is
$\operatorname{Tr}\rho_i^u\rho_i^v-\operatorname{Tr}\rho_{\bar i}^u\rho_{\bar i}^v$,
where the superscripts denote reductions of the two pure states and $\bar i$ the complementary sites. This is twice the indicated difference of purities with reversed sign.

The probability of exactly one minus sign is one at two sites by global antisymmetry. Suppose the lower bound at $n-1\ge2$ is $c$. Contract site $i$ on both slots against the same Haar vector. The result is zero or another decomposable antisymmetric vector. Integration with the dimension of the symmetric square gives exactly the local $P_i^+$ test, because the second moment is that projection divided by its rank. Hence the probability of exactly one minus, away from $i$ and with a plus at $i$, is at least $c\langle P_i^+\rangle$. Sum over $i$. Each one-minus pattern was counted $n-1$ times. By (5) the next lower bound is $c/2$. This proves the first line of (1).

In the notation of [mixed-wedge.md, §1](mixed-wedge.md), the one-minus probability at $i$ is $4w_i(A)$. Indeed a contraction of the normalized wedge on all other sites gives the local exterior product in its orthonormal basis, before the two column factors $1/\sqrt2$ in $A$. Thus
$$
       \sum_i w_i(A)\ge2^{-n},\qquad
       \sum_i F_i(A,A)\ge 2^{-n}\min_i t_i .                              \tag{6}
$$
Here $F_i(A,A)$ denotes the squared three-vector exterior coefficient norm, distinguished by its arguments from a swap operator.

## 4. A rank bound on several swap expectations

Consider a unit vector $\xi$ of Schmidt rank at most $r$ across $X:Y$. Select distinct tensor factors $X_j$, matching each to an equally sized factor $Y_{f(j)}$. The matches on the $Y$ side may repeat. Write $L_j$ for the swaps of these matched factors. Then
$$
                 \sum_j (-\langle \xi,L_j\xi\rangle)_+\le r(r-1).            \tag{7}
$$
To see this take $\xi=\sum_{s=1}^r\sqrt{p_s}\,x_s\otimes y_s$ in Schmidt form, reducing $r$ if necessary. Use the state $\sum_s\sqrt{p_s}|s\rangle\otimes x_s$ on a new central system and $X$. On each selected $X_j$ use the local filter with dual
$$
 \mathcal D_j^*(|s\rangle\langle t|)=
           r^{-1}\operatorname{Tr}_{\ne f(j)} |y_s\rangle\langle y_t| .
$$
The Choi matrix is positive by the Gram construction. The image of the identity is the average of $r$ density matrices, hence at most $I$. The unnormalized expectation of the central swap on success is exactly $\langle L_j\rangle/r$, by expanding the two Schmidt indices and using $\operatorname{Tr}[(U\otimes V)F]=\operatorname{Tr}(UV)$. Take the filters just for negative values and apply the first bound of (3). The matching on $Y$ only specifies the filters. All the operations take place on disjoint parts of $X$.

## 5. Three replicas

Here is a tensor estimate independent of $V$. Suppose a tensor $T$ has $m$ sites, each with slots $1,2,3$ in $\operatorname{Sym}^2\mathbb C^3\otimes\mathbb C^3$, and any additional spectator factors. Its Schmidt rank from the first two slots together to the third, with spectators assigned to either side, is at most three. On each site put $P_j=\mathsf S_j$ and $B_j=I-P_j$ within this space. Assume $\prod_j P_j T=0$. Then
$$
                  \sum_j\left\|B_j\prod_{l\ne j}P_l T\right\|^2
                                      \ \ge\ b_m\|T\|^2.                    \tag{8}
$$

First normalize. We bound the expected number of $P$ outcomes below by each of the three entries in the maximum in (2). For the last one, on the subspace symmetric in slots 1 and 2,
$$
       P_j=(I+F_{13}+F_{23})/3 .
$$
Use (7) with all $2m$ first and second slots as the disjoint $X$ factors and match both at each site to its third slot. This gives $\sum_j\langle P_j\rangle\ge(m-6)/3$.

For the middle entry, partially transpose every third slot, denoted by $\Gamma$ (one may also transpose the spectators on that side). The norm of $B_j^\Gamma$ is $2/3$. Indeed it is $(2I-\Phi_{13}-\Phi_{23})/3$ on the pair-symmetric space. On that space $\Phi_{13}+\Phi_{23}$ has eigenvalues zero and four. Its range there consists of $\Omega_{13}\otimes z_2+z_1\otimes\Omega_{23}$, on which a contraction gives four times the vector. The trace norm of the partial transpose of a pure state of Schmidt rank at most three is at most three, by summing all pairwise products of its Schmidt coefficients. It follows that
$\langle\prod_j B_j\rangle\le 3(2/3)^m$. Every other outcome contributes at least one $P$.

For the first entry we give the details of a two-site bound, valid even if the all-$P$ outcome is present. Take any two sites. By contracting the rest against basis elements on either side of the cut we may work on these sites alone with the same rank bound.

* On two-dimensional local spaces the range of $B$ is the isometric image of a qubit under
$$
 Jz=(\epsilon_{13}\otimes z_2+z_1\otimes\epsilon_{23})/\sqrt6,\qquad
                   \epsilon=|01\rangle-|10\rangle.
$$
It is pair-symmetric, killed by full symmetrization, and has dimension two. Tracing out the first two slots on $JXJ^*$ gives
$\mathcal N(X)=(2\operatorname{Tr}(X)I-X)/3$, by expansion on the four matrix units. Every unit vector in the range of $B_1 B_2$ therefore has reduced density on the two third slots at least $I_4/9$. Indeed $3\mathcal N=\operatorname{Tr}(\cdot)I+\epsilon(\cdot)^\top\epsilon^*$, viewing $\epsilon$ as the two-by-two skew matrix in this identity. In the tensor square, the pure trace term gives $I_4$, both terms with one trace are positive, and two transposes give a full transpose. Hence the squared overlap with any normalized vector of Schmidt rank at most three is at most $8/9$, by projecting the third slots onto its supporting space. Taking the unit vector along the $B_1B_2$ projection gives
$$
                   \|B_1B_2 T\|^2\le 8\|(I-B_1B_2)T\|^2 .
$$

* On qutrits project all three slots at each of the two sites onto the same random local two-plane, independently between sites. These projections preserve the rank bound and commute with $P,B$. The mean of the triple projection on the pair-symmetric space is
$$
                          (2/5)P+(1/4)B .
$$
Indeed the two irreducible unitary representations have shapes $[3],[2,1]$, of dimensions $10,8$ in dimension three and $4,2$ in dimension two. Invariance and traces give the formula. Thus, writing $p_{XY}=\langle X_1Y_2\rangle$, the bound on qubits gives
$$
           p_{BB}/16\le8\left[ (4/25)p_{PP}+
                                     (p_{PB}+p_{BP})/10\right].
$$
Consequently $p_{BB}\le(64/5)\langle P_1+P_2\rangle$. Also $1-p_{BB}\le\langle P_1+P_2\rangle$, so $\langle P_1+P_2\rangle\ge5/69$.

Summing over pairs proves the first entry. Now apply the same induction as in §3. The assertion (8) at one site is automatic. Contracting all three slots at one site against a common Haar vector preserves the rank bound, and the all-$P$ projection still vanishes on the remaining tensor. Integrating this time with the dimension of the symmetric cube and summing the induction inequalities counts every single-$B$ pattern $m-1$ times. This proves (2) and (8).

## 6. Application to the conditional-planes test

Fix $i$. Form
$$
        T_i=\mathsf A_i\prod_{\ell\ne i} P^+_{\ell,12}\, a^{\otimes3}
$$
and strip off the unit alternating vector at $i$, since its space is one-dimensional. The remaining tensor, including the three qubit labels as spectators, has Schmidt rank at most three across slots $12:3$. In fact the contraction against the alternating vector groups into three terms according to the value in slot 3 at $i$. All the pair projections act on the first side. The projection onto fully symmetric tensors at every remaining physical site vanishes, since it would force the three qubit labels to alternate. As in [mixed-wedge.md, (4)](mixed-wedge.md), $3\|T_i\|^2=F_i(A,A)$.

For each $j\ne i$, the squared norm of the single-$B_j$ term of (8) is $R_{ij}/2$. To check this set $U=\mathsf A_i\prod_{\ell\ne i,j}\mathsf S_\ell\,a^{\otimes3}$. It has $\mathsf S_j U=0$. Its reduced state at $j$ is invariant under simultaneous permutations of the three replicas there, since applying the same permutation to $j,Q$ gives just its sign on $U$. The mean of the three local transpositions equals $\mathsf S_j-\mathsf A_j$. Therefore
$$
        \langle U,P^+_{j,12} U\rangle
               =\tfrac12\langle U,(I-\mathsf A_j) U\rangle=R_{ij}/2 .
$$
Combining (8) and (6) gives
$$
           R(V)\ge \frac{2b_{n-1}}3 \sum_i F_i(A,A)
                  \ge\frac{2b_{n-1}}{3\cdot2^n}\min_i t_i .
$$
This proves the second line of (1).

At five copies the result has the following consequence conditional on the [four-copy proof](four-endpoint.md). By [common-plane-gap.md, (2)](common-plane-gap.md), some $\epsilon>0$ excludes negative witnesses when either one-sided minimum for the trace-two projectors is less than $\epsilon$. Thus for any putative negative five-copy witness its range and co-range must **each** have $R\ge b_4\epsilon/96$. The factor $1/2$ converting from trace two to trace one is included here. The radius and hence this threshold are unspecified. Neither the swap bounds nor this exclusion prove positivity at five unrestricted sites.


## 7. Checks

Run **python -B check_replica_monogamy.py** with NumPy, assertions enabled and the supporting scripts in the same directory. It checks the qubit isometry, the partial trace formula, the qutrit quadratic identity and small rational constants with integer arithmetic. It compares the filters with direct contractions, including the repeated use of a matched slot in (7). It also checks the two-replica identities on 42 planes, and the three-replica relations directly on 18 of these. The largest numerical discrepancy was below $1.45\cdot10^{-15}$ in check_replica_monogamy.log. The estimates for all inputs above are analytic.
