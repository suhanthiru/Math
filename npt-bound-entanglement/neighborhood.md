# Stability near a product of full-rank pairs

This strengthens the endpoint result of §3 of [the note](draft.md). Use the same notation and assume an even number $k$ of qutrit sites, all grouped into pairs. Let $p$ be a unit product of vectors on these pairs and $y_i$ the smallest divided by largest Schmidt coefficient of pair $i$. Put
$$
    h=2^k,\qquad c=\tfrac14 \min_i y_i^2,\qquad m=\frac{c}{h(h+1)}.
$$
If a support plane contains $p$, then $q_k(1/2,C)\ge m\|C\|_F^2$ for every matrix supported on that plane on the specified side. Thus the result is strict whenever every pair has rank three. More generally, if the plane contains a unit $p'$ with $\min_{\theta}\|p'-e^{i\theta}p\|\le r$, the lower bound is $(m-2r)\|C\|_F^2$. This permits genuinely entangled vectors across the original pair partition.

For four qutrit sites, the bound is $m=\min(y_1^2,y_2^2)/1088$. A distance of at most $\min(y_1^2,y_2^2)/2176$ therefore suffices to exclude the witness at the endpoint. These conservative radii are sufficient conditions only.

## Strengthened local pencils

Work in real Schmidt bases by simultaneous local changes of basis. For a pair put
$$
 S=P-PV(V^*PV)^{-1}V^*P .
$$
The same $K$ as in the main proof satisfies
$$
 P+K\succeq \tfrac14 P,\qquad P-K\succeq \tfrac{y^2}{4} S.
$$
The two exact coefficient tests are in [gap.py](gap.py) and [gap.json](gap.json). The code checks $V^*PV=V^*MV$ in the real basis and builds $S$ by the same denominator clearing as $R$. It checks all pivots throughout $0<y<x<1$ and the original matrix inequality extends to the closed chamber by continuity.

After congruence by $P^{-1/2}$, $S$ is the orthogonal projector off the columns of $P^{1/2}V$. Also $(P-K)V=0$. Indeed the symmetric real $M-R$ kills $V$, so its row partial transpose kills $V$ as well, by transposing the column blocks of this symmetric matrix. The same applies to the correction since the projection of $p$ onto levels 0 and 1 is its two-level reference. Hence $T=P^{-1/2}K P^{-1/2}$ equals the identity on those columns and has remaining spectrum in $[-3/4,1-y^2/4]$.

Tensoring the eigenbases shows that the product contraction has upper bound $1-c$ on the complement of the product column space. Any such product eigenvector uses a complementary direction at least once. Every negative factor has magnitude at most $3/4$. Returning to the original metric gives $P-K\succeq cS$ on the full system with the same formula for $S$ using the product $p$.

## From a Schur bound to a plane bound

Let $u$ be a unit second direction orthogonal to $p$. For any unit $w$,
$$
 \langle\bar u\otimes w,S(\bar u\otimes w)\rangle
 =\min_z \langle \bar u\otimes w+Vz,P(\bar u\otimes w+Vz)\rangle\ge 1/h
$$
since $P\succeq I/h$ and $p$ is real. The decomposition in §3 therefore gives $\langle u\otimes w,(M-R)(u\otimes w)\rangle\ge c/h$.

Fix unit column vectors $z,w$ and take the compression of $M$ to the orthonormal vectors $p\otimes z,u\otimes w$. Write its entries $a,b$ on the diagonal and $d,\bar d$ off the diagonal. Minimizing over the first scalar instead of the whole first column gives $b-|d|^2/a\ge c/h$. Both diagonal entries are at least $1/h$ by partial transpose on products and at most 1 by $\|M\|=1$. The smaller eigenvalue is at least the determinant divided by the trace, hence at least $(c/h)a/(a+b)\ge m$. Varying $z,w$ proves the claim.

Finally a unitary taking $p'$ to a phase of $p$ can be chosen to differ from the identity in operator norm by exactly their phase-adjusted distance, by a rotation on their span. Apply it on the row side to compare the two forms. Since $\|M\|=1$, the change is at most $2r\|C\|_F^2$. Taking adjoints handles the column side. For four copies and a nonnegative endpoint margin, all smaller $t\in[0,1/2]$ follow from the verified three-copy result by expansion.

## A refinement using the Schmidt coefficients

For a normalized pair let $\ell_i$ be its largest squared Schmidt coefficient. Directly expanding the partial transpose test in Schmidt bases gives
$$
 D_i=I-\tfrac12(\rho_{i,1}\otimes I+ I\otimes\rho_{i,2})+\tfrac14|p_i\rangle\langle p_i|,
$$
where the $\rho_{i,j}$ are the one-site marginals. Thus $D_i\succeq\max(1/4,1-\ell_i) I$. The preceding proof works with $a\ge A=\prod_i\max(1/4,1-\ell_i)$ in the determinant-to-trace estimate. One may use $m=cA/[h(1+A)]$ instead. For two maximally entangled qutrit pairs this gives $m=1/208$ and a radius of $1/416$.

## Second calculation

[audit_gap.py](audit_gap.py) rebuilds the operators using the direct $M$ matrices and a separate fraction-free inverse for dimensions 3 and 2. It reads only component indices and pivot permutations from the supplied gap data. It checks every pivot before elimination, and only cancels an optional common polynomial factor when its positivity is certified. The independently built lower and upper pencils had ranks 81 and 72, respectively. No grid or floating eigenvalue entered these comparisons.
