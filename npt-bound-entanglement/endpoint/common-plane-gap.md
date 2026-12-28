# Common local planes at four copies and a five-copy exclusion region

> **Conditional research draft.** The positive bounds depend on the [four-copy proof draft](four-endpoint.md), which awaits outside review. No numerical five-copy radius is established.

28 December 2026. We use the [computer-assisted four-copy endpoint](four-endpoint.md), including its equality classification. Its [compact-input reconstruction](four-replay-report.md) passed. This note adds analytic consequences with unspecified positive constants. In particular there is a five-copy neighborhood in the **unrestricted** witness space on which the endpoint holds. This leaves a compact part of the five-copy problem open.

## 1. Results

Write $q_n(C)=\sum_{S}(-1/2)^{|S|}\|\operatorname{Tr}_S C\|_F^2$, $p=\|C\|_F^2$, $\Delta=(\sigma_1-\sigma_2)^2$. All matrices here have complex rank at most two on $n$ qutrits. Use a plane $V$ containing the range and a plane $W$ containing the co-range. Define
$$
 D_i(V,W)=\lambda_{\min}\operatorname{Tr}_{\ne i}(P_V+P_W),
                       \qquad D(V,W)=\min_i D_i(V,W).
$$
Thus $D_i$ is the least combined squared mass outside a **common** local plane. A site is restricted if at least one of the two planes has local rank at most two there. In particular the two supports can differ. Put
$$
 \delta(V,W)=\min_{i,\ U\in\{V,W\}}\lambda_{\min}\operatorname{Tr}_{\ne i}P_U .
$$
The projectors have trace two before reduction.

1. For four copies there is $c>0$ such that
$$
                 q_4(C)\ \ge\ c\,\{p D(V,W)+\Delta\}.                         \tag{1}
$$
More generally, for every fixed $n$ the same lower bound holds for $q_n$ with some coefficient $c_n>0$ on the class with **at most four unrestricted sites**. For the singular-value term alone [flow-gap.md](flow-gap.md) gives a rate uniform in $n$ after scaling by $2^{-n}$.
2. For **five copies** there exist $c_5,\epsilon>0$ such that
$$
          \delta(V,W)<\epsilon \quad\Longrightarrow\quad
                 q_5(C)\ge c_5\,\{p D(V,W)+\Delta\}.                          \tag{2}
$$
Every nonzero endpoint zero here is a spin wedge as in [four-endpoint.md, (12)](four-endpoint.md). Thus every negative witness would have to stay uniformly away from a local plane on either side at every site. The result permits all ten one-site supports to have full rank. The same exclusion region is nonnegative at $0\le t\le1/2$, with strict positivity for $C\ne0$ below $1/2$.
3. Section 4 gives a different remainder for complex **symmetric** matrices using Pauli multiplication. Section 5 rules out a proposed sharp version of that remainder by exact examples.

The common-plane term in (1) implies a version of [Tomar, Conjecture 7.1](https://hexagonmath.org/pdf/2611.00466v1#page=14) on four qutrits with an unspecified coefficient, since $D$ dominates each one-sided minimum. No claim is made for the conjectured coefficient $1/16$.

## 2. The projection estimate at a zero

It suffices to consider $p=1$. A nonzero spin wedge has rank two with equal singular values. Choose any essential active site $i$ in its representation. Such a site exists by [spin-neighborhood.md, §2](spin-neighborhood.md). For rank-two matrices near that center set
$$
           L_i(C)=\operatorname{Tr}_{\ne i}
               \left[(CC^*)^{1/2}+(C^*C)^{1/2}\right].
$$
Let $R$ project onto its two leading directions, extended by identities on the other sites, $K=RCR$, and $e=\lambda_{\min} L_i(C)$. Then locally, with some $\gamma>0$,
$$
 \begin{split}
 q_n(C)&\ge q_n(K)+\gamma e,\\
 e&\ge \sigma_2 D_i(V,W),\qquad
 \|C-K\|_F^2\le \sigma_1 e .                                                  \tag{3}
 \end{split}
$$
This step is valid for every $n$. There is no endpoint hypothesis on the spectators in (3).

Indeed take a continuous factorization $C=AB^*$ with $AA^*=(CC^*)^{1/2}$, $BB^*=(C^*C)^{1/2}$. For instance take a continuous orthonormal frame $U$ of the range and use $A=(CC^*)^{1/4}U$, $B=C^*(CC^*)^{-1/4}U$, with the inverse on the support. At the center the local stacked row Gram has rank two, hence a gap at the cutoff. The extra-row quadratic form (5) of [spin-neighborhood.md](spin-neighborhood.md) is positive semidefinite there and its kernel consists precisely of the two stacked retained rows, by Lemma 3 there. This statement is unchanged by right multiplying the factors by $S,S^{-*}$, respectively, for any invertible two-by-two $S$. The same change on the extra rows leaves all matrix products in that form unchanged.

The omitted row pair of the balanced factors is orthogonal to the retained row pairs. Its squared norm is $e$. By the spectral gap on that orthogonal complement and continuity, the quadratic term is bounded below by a positive multiple of $e$ nearby. The remaining term has magnitude $O(e^2)$. This is exactly the argument up to (10) in the cited proof, before any use of lower-copy positivity. It proves the first line of (3). For the next line the two square roots dominate $\sigma_2 P_V,\sigma_2 P_W$, respectively. The error $C-K=(I-R)C+RC(I-R)$ is an orthogonal sum. Bound its squared norm by $\|(I-R)C\|_F^2+\|C(I-R)\|_F^2$, then use $CC^*\preceq\sigma_1(CC^*)^{1/2}$ and its co-range analogue.

## 3. Uniformity and the fifth site

For the class in part 1, nonnegativity, the spin-zero classification and a positive multiple of $\Delta$ are given by [flow-gap.md, §§4–5](flow-gap.md). At a zero, $K$ still has at most four unrestricted sites. Both projections at $i$ preserve restrictions elsewhere and give a restriction at $i$. Thus (3) gives $q_n(C)\ge\gamma\sigma_2 D$, with $\sigma_2$ bounded away from zero nearby. For normalized triples $(C,V,W)$ with at least $n-4$ restricted sites the parameter space is compact. At points of positive value use $D\le4,\Delta\le1$, and at zeros use these local neighborhoods. A finite cover gives the common-plane bound. Combining it with the singular-value bound and taking half the lesser coefficient gives part 1.

At five sites consider the compact set of normalized triples with $\delta=0$. Their values are nonnegative and their zeros are spin wedges by part 1 and the classification already cited. For a zero, (3) holds for **all** nearby triples. Regardless of any restrictions on $C$, the projected $K$ has a common plane at $i$, so part 1 gives $q_5(K)\ge d\Delta(K)$, $d>0$. By the singular-value perturbation inequality,
$$
              \Delta(C)\le 2\Delta(K)+4\|C-K\|_F^2 .
$$
Equations (3) now give the two remainders locally. Equality implies $e=0$, whence $C=K$, and the classification applies. Near each point of positive value continuity supplies a positive lower bound. A finite cover of $\delta=0$ has a positive lower bound for $\delta$ on its compact complement, if nonempty. This gives (2). For $0\le t<1/2$ expand each local matrix as $(1-2t)I+2t(I-\Phi/2)$, where $\Phi=|\Omega_3\rangle\langle\Omega_3|$. The pure identity term is strictly positive on nonzero inputs. All terms with fewer than five endpoint factors are nonnegative by slicing and the four-copy result. This proves the interval assertion.

An independent way to see the four-copy common-plane bound uses the strict spin test of [flow-gap.md, §3](flow-gap.md). In its notation with $A^*A=I/2,\ \|B\|_F=1,\ p=1/2$, the projections in [mixed-wedge.md, (4)](mixed-wedge.md) on two $a$'s and a third letter $a$ or $b$ annihilate the five-slot spin space. At an active site all three vectors lie in one local plane. At a spectator the first two rows coincide up to scale after contracting every other physical site against two identical covectors. Their exterior product then vanishes. Consequently $q_4$ dominates a positive multiple of $\sum_i[F_i(A,A)+F_i(A,B)]$. In the coefficient notation there, this sum dominates
$$
             \sum_i w_i(A)\,\lambda_{\min}\big(\rho_i(A)+\rho_i(B)\big).
$$
The sum of the $w_i(A)$'s has a positive minimum by compactness and existence of an essential site for every plane. Where the second singular value is bounded below, $AA^*+BB^*$ dominates a fixed positive multiple of $P_V+P_W$. The remaining neighborhood of rank one is strictly positive by the dyad bound and compactness. This yields the same four-copy conclusion.

## 4. A Pauli product remainder for complex symmetric matrices

Let $\sigma_1,\sigma_2,\sigma_3$ in this section denote the usual Pauli matrices $X,Y,Z$, and define
$$
        L_n(u)=\sum_{\mathbf i} u_{\mathbf i}
                    \sigma_{i_1}\otimes\cdots\otimes\sigma_{i_n},\qquad
        T_n(u,w)=2^{-n}\|L_n(u)L_n(w)^*\|_F^2 .
$$
Use $L_0(u)=u$ on scalars. For arbitrary complex vectors $u,w$, put
$$
                         C=\tfrac12(uw^\top+wu^\top).
$$
These matrices exhaust the symmetric matrices of rank at most two by complex symmetric diagonalization by congruence. The following inequality holds for some $a>0$ independent of $n,u,w$,
$$
                       q_n(C)\ge a\,4^{-n} T_n(u,w),                         \tag{4}
$$
provided all but at most four sites have a real local plane containing both $u,w$. A real local plane means the complex span of two real vectors. There is also a positive coefficient for arbitrary symmetric inputs in the five-copy neighborhood (2). In particular, for real $x,y$ take $u=x+i y,\ w=\bar u$. Then $C=xx^\top+yy^\top$ and $T_n(u,w)=2^{-n}\|L_n(u)^2\|_F^2$.

**Removing a real local plane.** We may use real rotations to put that plane on coordinates 1 and 2. Such rotations preserve $T_n$ since conjugating all three Pauli matrices by the same two-by-two unitary realizes any rotation. Equivalently the local product rule is
$$
             (x\cdot\sigma)(y\cdot\sigma)=(x^\top y) I+i(x\times y)\cdot\sigma ,
$$
which is covariant under rotations. With $f_\pm=(e_1\pm i e_2)/\sqrt2$, write $u=f_+\otimes u_++f_-\otimes u_-$ and similarly for $w$. The two Pauli matrices of $f_\pm$ are $\sqrt2$ times the opposite off-diagonal matrix units. Hence
$$
 T_n(u,w)=2\sum_{j=\pm}T_{n-1}(u_j,w_j),\qquad
 C_{f_j,f_{-j}}=\tfrac12(u_j w_j^\top+w_j u_j^\top).                       \tag{5}
$$
The second identity uses the transpose in $C$ and $\bar f_j=f_{-j}$. In a decomposition of the local traceless projection by the three Pauli bases as in [adaptive-qubit.md, (6)](adaptive-qubit.md), keep the two terms of the circular basis. Each of the other four terms is a lower-copy form at a matrix of rank at most two. When the remaining sites have at most four unrestricted positions those terms are nonnegative by part 1. This gives
$$
                q_n(C)\ge \tfrac12\sum_{j=\pm}q_{n-1}(C_{f_j,f_{-j}}).
$$
Thus a lower bound by $d T_{n-1}$ at the two slices yields one by $(d/4)T_n$. Only the two retained slices have to be symmetric.

**Induction through four unrestricted sites.** At one site direct multiplication gives $q_1(C)=T_1(u,w)/2$. For $2\le n\le4$, suppose a positive coefficient is available at $n-1$, and normalize $p=1$. If $C$ has rank two, take the common plane minimizing $D$ in (1). It can be taken real because $W=\bar V$. Write $R$ for its projector and $K=RCR$. Then $K$ has the symmetric factorization with $Ru,Rw$. Both pairs $C,RC$ and $RC,K$ span only matrices of rank at most two, by their common co-range and range respectively. The form is positive semidefinite on each span. Its full operator norm is one, so
$$
       \sqrt{q_n(K)}\le\sqrt{q_n(C)}+\|(I-R)C\|_F+\|RC(I-R)\|_F
                          \le\sqrt{q_n(C)}+2\sqrt D .                       \tag{6}
$$
The last estimate follows since $CC^*\preceq P_V,\ C^*C\preceq P_W$.

Orthogonality of Pauli strings gives $\sqrt{T_n(u,w)}\le2^{n/2}\|u\|\|w\|$, and $\|u\|^2\|w\|^2\le 2p$ by expanding the norm of $C$. Also $\|(I-R)u\|\le\sqrt D\,\|u\|$ and likewise for $w$, since both belong to $V$. Consequently
$$
            \sqrt{T_n(u,w)}\le\sqrt{T_n(Ru,Rw)}+
                                       2^{(n+3)/2}\sqrt D .                 \tag{7}
$$
By (1), $D$ is bounded by a fixed multiple of $q_n(C)$. Use (5) and induction at $K$, then (6) and (7). This proves the next positive coefficient. At rank one the same conclusion follows from $q_n(C)\ge2^{-n}p$ and the elementary upper bound on $T_n$. The zero case is immediate. Take the minimum of the four resulting coefficients after multiplying by $4^n$, and include coefficient one at zero sites. Repeated (5) proves (4) with this common $a$.

At five copies near a zero used in (2) take the projection in (3), which is real for symmetric $C$. In (7) replace $D$ with the loss at that particular plane, namely $\operatorname{Tr}[(I-R)(P_V+P_W)]$. It is bounded by $e/\sigma_2(C)$, where $\sigma_2(C)$ denotes the smaller singular value. Here that singular value stays bounded away from zero. Now (3) bounds both $e$ and $q_5(K)$ by fixed multiples of $q_5(C)$, and (5) at $K$ leaves four sites. This gives the same conclusion in these neighborhoods. On the rest of the finite cover in §3 use the positive lower bound and $T_5\le 2^6 p$. We can decrease the common $a$ if needed.

## 5. An attempted sharp coefficient fails

For $C=xx^\top+yy^\top$ with real $x,y$, a candidate bound $q_n(C)\ge 2^{-n}T_n(z,\bar z)$, $z=x+i y$, would be sharp at one site. It fails even for a multiple of a real rank-two projector. Denote
$$
  A=|00\rangle+|11\rangle,\quad B=|01\rangle-|10\rangle,\quad
  D=|00\rangle-|11\rangle,\quad G=|01\rangle+|10\rangle
$$
in local coordinates numbered from zero. Use
$$
 \begin{array}{ll}
 n=3:& x=|0\rangle A+|2\rangle B,\quad y=|1\rangle A,\\
 n=4:& x=|02\rangle A+|12\rangle B,\quad y=|20\rangle D+|21\rangle G.
 \end{array}
$$
At four sites the real columns are orthogonal with squared norm four each. Both examples have positive Werner value.

| $n$ | $q_n(C)$ | $q_n(xy^\top-yx^\top)$ | $T_n(z,\bar z)$ | attempted bound |
|---|---:|---:|---:|---:|
| 3 | $15/2$ | 10 | 72 | 9 |
| 4 | 6 | 16 | 128 | 8 |

Run **python -B check_pauli_obstruction.py**. It uses only Python integer and rational arithmetic. It evaluates both Werner forms by direct partial traces and separately checks the identities
$$
 2^{n+1}q_n(C)=d+e,\qquad
 2^{n+1}q_n(xy^\top-yx^\top)=d-e ,
$$
where $d,e,T_n(z,\bar z)$ are the expectations on $z\otimes z$ of the tensor powers of $2I-F,2\Phi-I,\Phi+I-F$, respectively. The first two identities follow by expanding $zz^*$ and $\bar z z^\top$, as in [harmonic-paths.md, §6](harmonic-paths.md). The third follows from the Pauli product rule, with the dot and exterior products orthogonal in normalized Hilbert–Schmidt norm. Appending a real unit basis vector at each extra site retains the violation at every larger copy count. Each Pauli factor then squares to identity, while the Werner value halves.

For numerical checks of the slicing and normalization rules run **python -B check_common_plane.py** with NumPy and check_adaptive.py. The 40 complex tests in check_common_plane.log had maximum scaled error below $2.37\cdot10^{-16}$. They do not determine the constants in (1), (2) or (4). The small integer calculations verify the counterexamples independently of any computer-assisted endpoint claim.
