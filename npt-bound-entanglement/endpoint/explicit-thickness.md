# An explicit local-eigenvalue bound for three qutrit copies

28 December 2026. This makes the coefficient in one of the consequences of [spin-neighborhood.md](spin-neighborhood.md) explicit, using the independent certified [alternating bound](alternating-bound.md).

For a two-plane $V$ in three qutrits put
$$
 \nu(V)=\min_i\lambda_{\min}\big(\operatorname{Tr}_{\ne i}P_V\big).
$$
Each reduced projector has trace two. For every complex matrix $C$ of rank at most two, with range and co-range in planes $V,W$, respectively,
$$
 \boxed{ q_3(C)\ \ge\
   \frac{\max\{\nu(V),\nu(W)\}}{32\,914\,350}\,\|C\|_F^2.}          \tag{1}
$$
Equivalently the minimum on the unit Frobenius sphere with range in $V$ is at least $\nu(V)/32\,914\,350$. The coefficient is much smaller than the $1/8$ asked for in [Tomar, Conjecture 7.1](https://www.mefyi.com/papers/werner-endpoint-inequality/werner-endpoint-inequality.pdf#page=11).

Let $a=\operatorname{vec}(U/\sqrt2)$ for an orthonormal frame of $V$ with auxiliary label $Q$. Its reduced density matrices are $\rho_L$, with $\rho_Q=I/2$. For a density matrix use the linear entropy $S(\rho)=1-\operatorname{Tr}\rho^2$. Let $\mathsf A_i$ project the three replicas at site $i$ to their alternating subspace. Write
$$
 d_i=\|\mathsf A_i(1-\mathsf A_j)(1-\mathsf A_k)a^{\otimes3}\|^2,
          \qquad \{i,j,k\}=\{1,2,3\}.
$$
We prove $\max d_i\ge\nu(V)/15309$. This is a geometric statement about one plane and the proof below is analytic. For rank two, [the exact three-copy comparison](alternating-bound.md) gives $q_3(C)\ge \|C\|_F^2\sum_i d_i/2150$. Apply this also to $C^*$. For lower ranks use the strict rank-one bound $1/8$, or homogeneity at zero.

## 1. Projection estimates

Let $T:\mathbb C^3\to \mathbb C^3\otimes H$ be an isometry, $\tau=TT^*/3$, and $P_x=I-xx^*$ for a uniformly random unit $x\in\mathbb C^3$. Put $G=T^*(P_x\otimes I)T$. Then
$$
                        \mathbb E\det G\ge\tfrac14 S(\tau_H).       \tag{2}
$$
Indeed $L=I-G$ is a positive contraction with $\mathbb E\operatorname{Tr} L=1$. Write $e_2(B)$ for the sum of pairwise eigenvalue products. Since $3\det L\le e_2(L)$,
$$
 \mathbb E\det G\ge\tfrac23\mathbb E e_2(L),\quad
 \mathbb E e_2(L)=
 \frac{6+9(\operatorname{Tr}\tau_{\mathbb C^3}^2-
                    \operatorname{Tr}\tau_H^2)}{24}.
$$
To see the second identity insert $\mathbb E(xx^*)^{\otimes2}=(I+F)/12$ into $2e_2(L)=(\operatorname{Tr}L)^2-\operatorname{Tr}L^2$. The four contractions on $TT^*\otimes TT^*$ give $9,9\operatorname{Tr}\tau_{\mathbb C^3}^2,-3,-9\operatorname{Tr}\tau_H^2$. Purity on a qutrit is at least $1/3$, giving (2).

We also need the following elementary polynomial comparison. Suppose $f(x),g(x)$ are squared norms of vectors of holomorphic homogeneous polynomials of degrees three and two, respectively. Then
$$
                       \mathbb E fg\ge\tfrac27\mathbb E f\,\mathbb E g.
                                                                    \tag{3}
$$
It suffices to consider one scalar component of each. Let $v,w$ be their symmetric coefficient tensors. The squared norm of the symmetrization of $v\otimes w$ is at least $\|v\|^2\|w\|^2/\binom52$. Indeed in its inner product with $v\otimes w$ the permutations preserving the two groups give this contribution. Any other permutation, after permuting within the two groups at either end, exchanges $l$ slots of one with $l$ of the other. Its contribution is the trace of the product of the two positive $l$-slot reductions, hence nonnegative. The integral of a squared polynomial divides the symmetric tensor norm squared by $\dim\operatorname{Sym}^r(\mathbb C^3)$, by invariance and trace. The dimensions at $3,2,5$ are $10,6,21$, giving $10\cdot6/(10\cdot21)=2/7$.

Now use an isometry $T:\mathbb C^3\to H_j\otimes H_k\otimes Q$, and let $\omega$ be the unit alternating product of its columns. Put $\tau=TT^*/3$. For independent $x,y$ on the two qutrit spheres, denote
$$
 f=\det T^*(P_x\otimes I)T,\quad
 F=\det T^*(P_x\otimes P_y\otimes I_Q)T,\quad
 g=2e_2((P_x\otimes I_Q)\tau_{jQ}(P_x\otimes I_Q)).
$$
In these expressions the determinant applies to the full compressed three-by-three matrix. At fixed $x$ with $f>0$, make the projected columns orthonormal by right multiplication by $G^{-1/2}$. Their normalized projector dominates $(P_x\otimes I)\tau(P_x\otimes I)$ since $G\le I$. The same domination holds after tracing out $k$. For a normalized density $S=2e_2$, and $e_2$ is monotone on positive matrices under the Loewner order by eigenvalue monotonicity. Thus (2), applied at $k$, gives
$$
                             \mathbb E_y F\ge fg/4.
$$
This holds also at $f=0$. Both $f$ and $g$ have the required polynomial forms in (3). Replace $P_x$ in a squared norm by the exterior multiplication map $u\mapsto x\wedge u$, whose Gram matrix is $P_x$ for unit $x$. For $f$ take the squared norm of the wedge of the three mapped columns of $T$. For $g$ take twice the squared Frobenius norm of the exterior square of the mapped $\tau_{jQ}^{1/2}$. Moreover $\mathbb E g\ge S(\tau_{jQ})/3$, since $\mathbb E P_x^{\otimes2}=(5I+F_{\rm swap})/12\succeq I/3$ on the two $j$ slots, including when restricted to exterior pairs on $jQ$. Applying (2) and (3) yields
$$
                    \mathbb E F\ge S(\tau_{jQ})S(\tau_{kQ})/168.     \tag{4}
$$

In the other direction $F=\langle\omega,(P_x\otimes P_y\otimes I)^{\otimes3}\omega\rangle$. The mean of $P_x^{\otimes3}$ is scalar on each of the three permutation types, with eigenvalues $2/5,1/4,0$ on symmetric, standard and alternating types. The values are ratios of dimensions at two and three variables. Equivalently use the trace $8$, symmetric trace $4$, alternating trace zero and standard dimension $16$ at dimension three. The all-symmetric choice on $j,k$ is absent on $\omega$, since it would require three alternating qubit slots at $Q$. Hence
$$
                   \mathbb E F\le\tfrac1{10}
                     \|(1-\mathsf A_j)(1-\mathsf A_k)\omega\|^2.   \tag{5}
$$

## 2. Choosing a physical site

If $\nu(V)=0$ the geometric claim is immediate. Otherwise let $\alpha_i\ge\beta_i\ge\gamma_i>0$ be the eigenvalues of $\rho_i$ and put $s_i=S(\rho_{iQ})$. In a Schmidt decomposition at $i$, use the three orthonormal partner vectors as the columns of $T$. Alternation at $i$ leaves their alternating product with squared prefactor $\alpha_i\beta_i\gamma_i$. Also
$\tau\succeq\rho_{jkQ}/(3\alpha_i)$. This is a convex mixture relation between states, so concavity of linear entropy gives $S(\tau_{jQ})\ge s_j/(3\alpha_i)$, and similarly for $k$. By (4)–(5)
$$
             d_i\ge\frac5{756}\,\gamma_i\,\frac{\beta_i}{\alpha_i}s_j s_k.
                                                                    \tag{6}
$$

Here is a uniform choice of $i$. Write $p_i=\lambda_{\max}(\rho_{iQ})$ and $\delta_i=1-\alpha_i$. Then
$$
              p_i\le \tfrac12+\delta_i,\qquad
              \max_i\delta_i\ge\tfrac16.                           \tag{7}
$$
For the first bound separate the largest spectral term $p_i\phi_i\phi_i^*$. Its reduction on $Q$ is bounded by $I/2$, so its reduction on $i$ has norm at most $1/2$ by the Schmidt decomposition. The residual has trace $1-p_i$, giving $\alpha_i\le1/2+1-p_i$. For the second bound, the three leading local directions have simultaneous probability at least $1-\sum\delta_i$ but at most $1/2$, since $\rho_{123}$ has norm $1/2$.

At most one $p_i$ exceeds $13/16$. Indeed for the lifted projections $R_i=|\phi_i\rangle\langle\phi_i|\otimes I$ and $R_j$ we have
$$
               p_i+p_j\le1+\|R_iR_j\|\le 1+\frac1{2\sqrt{p_i p_j}} .
$$
The first estimate follows by taking the row of the two isometric inclusions of the ranges, and bounding its Gram matrix with identity diagonal blocks. The cross block contracts the $Q$ indices of the two vectors. Its norm is at most the product of their largest Schmidt coefficients, bounded as in (7). At $p_i=p_j=13/16$ the left side already exceeds the right side. For $p_j\le13/16$, $s_j\ge39/128$, since the spectrum is majorized by $(13/16,3/16,0,\ldots)$.

If some $p_i>13/16$, select that $i$, so $\delta_i>5/16$. Otherwise take a site maximizing $\delta_i$. In either case both other entropies are at least $39/128$. Since $\beta_i\ge\delta_i/2$, for $\delta_i\ge3/10$ this gives
$$
                 \frac{\beta_i}{\alpha_i}s_j s_k
                   \ge \frac3{14}(39/128)^2\ge 8/405.
$$
In the remaining case $\delta=\delta_i=\max_l\delta_l\in[1/6,3/10]$. By (7) the other spectra are majorized by $(1/2+\delta,1/2-\delta,0,\ldots)$, so
$$
 \frac{\beta_i}{\alpha_i}s_j s_k\ge
             \frac{\delta(1-4\delta^2)^2}{8(1-\delta)}\ge 8/405.
$$
For the last inequality the derivative has the sign of $1-20\delta^2+16\delta^3$, decreasing on this interval, so the minimum occurs at an endpoint. Inserting $\gamma_i\ge\nu(V)/2$ in (6) gives $d_i\ge\nu(V)/15309$, as claimed.


## 3. Checks

Run the [exact alternating comparison](alternating-bound.md) with the pinned inputs documented in [the three-copy classification](zeros-three.md). The new geometric reduction above adds no numerical assumptions. For an exact check of the rational constants and a separate seeded regression, run

    python check_thickness.py

The diagnostic computes the unit alternating tensor directly in each Schmidt frame. It checks (4)–(6) using the averaged projection operator on the three permutation types, together with the site-selection inequalities. All 180 site tests passed, see check_thickness.log. The samples are not used for any constant.
