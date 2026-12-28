# Detecting qubit planes with arbitrary spectators by three replicas

28 December 2026. This criterion concerns the geometry of a two-plane. It applies at every copy count. It does not assume nonnegativity of the Werner form.

## 1. Criterion

Let $V\subset\bigotimes_{i=1}^n H_i$ be a two-plane, $2\le\dim H_i<\infty$. Take an orthonormal frame, divided by $\sqrt2$, and append the column label $Q=\mathbb C^2$ to obtain a unit vector $a$. Let $\mathsf A_i,\mathsf S_i$ be the orthogonal projections onto the alternating and symmetric parts of three replicas at site $i$. Define
$$
 R_{ij}(V)=\left\|\mathsf A_i(1-\mathsf A_j)
                \prod_{l\ne i,j}\mathsf S_l\,a^{\otimes3}\right\|^2,
             \qquad R(V)=\sum_{i\ne j}R_{ij}(V).                  \tag{1}
$$
The products here are only over physical sites. These numbers are independent of frame since all applications of the qubit unitary commute with the tests. For $n=1$ the sum is empty.

**Theorem.** $R(V)=0$ if and only if, after ordering sites, there is a nonempty subset $J$ and
$$
                V=V_0\otimes s,\quad
                V_0\subset\bigotimes_{i\in J} U_i,\quad
                \dim U_i=2,\qquad 0\ne s\in\bigotimes_{l\notin J}H_l .
                                                                    \tag{2}
$$
The same vector $s$ serves the entire plane. Its entanglement within the spectator sites is unrestricted. The active set may be taken to consist exactly of the essential sites in the proof.

On such a plane $q_n(C)\ge0$ for every $C$ with range in $V$, by the qubit projection and strictly positive spectator metric in Section 5 of [spin-neighborhood.md](spin-neighborhood.md). There exists a rank-two zero with that range, and all such zeros have spin-wedge form with the essential active set. This part holds even without any lower-copy assumptions. Thus (1) detects exactly the planes occurring as ranges of the spin-wedge family of [Mishra and Senthilkumar, Section 8](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md).

For four qutrits, Section 5 of the neighborhood proof and compactness show that for some $\epsilon>0$, every $V$ with $R(V)<\epsilon$ has nonnegative form on all matrices with range in $V$. This conclusion uses the verified three-copy bound. A possible negative example must have $R\ge\epsilon$ on both sides. No numerical $\epsilon$ is asserted.

## 2. Proof of the criterion

Represent the two columns by multilinear polynomials $f,g$ in independent complex covectors at the sites. A site is essential if $f/g$ depends on it as a rational function. Their greatest common divisor uses exactly the other sites by multihomogeneity and cancellation, as in Section 2 of the neighborhood proof. This argument works in any local dimension. At least one site is essential since the columns are independent.

Fix $i$ and contract every site other than $i$ against a tuple $z$ of covectors. Call the resulting matrix $U(z)=[u(z),v(z)]\in H_i\otimes\mathbb C^2$, with the two columns now local vectors. At an essential $i$ it has rank two on a dense open set, because the two linear forms at $i$ are then generically independent.

Suppose $R_{ij}=0$. Change only the $j$ covector in $z$ to get $z'$. Then
$$
           u(z)\wedge v(z)\wedge w(z')=0,\quad w=u,v.              \tag{3}
$$
Indeed the first two replicas at $j$ use the same covector, killing their alternating part on three slots. The remaining physical contractions outside $i,j$ use three identical covectors. Testing the qubit slots against the two distinct labels and either third label now gives (3) by alternating the $i$ slots.

For an essential $i$, (3) makes the plane spanned by the columns of $U(z)$ independent of coordinate $j$ wherever both matrices have rank two. If (1) vanishes, it is independent of every such $j$. To see constancy directly take a generic pair of tuples and replace their covectors one by one. All intermediate tuples have rank two simultaneously, since there are finitely many nonzero minor conditions on a dense open set. The initial and final planes agree. By polynomial continuation all columns of $U(z)$ lie in one fixed two-plane even on the exceptional set. Since product covectors span the dual, the local support of $V$ at $i$ has dimension two. Extract the common polynomial factor on the inessential sites to obtain (2).

Conversely if (2) holds, the alternating projector at an active $i$ annihilates the frame tensor cube. At a spectator $i$, perform the symmetric projections on all sites other than $i,j$ by testing against three identical covectors at each. These powers span the symmetric cube. If $j$ is active, the contracted spectator vector at $i$ is fixed and the alternation vanishes. If $j$ is a spectator, the remaining tensor factors as a vector on $i,j$ times a vector on $Q$. The cube of the former is invariant under simultaneous permutations of $i,j$. Its alternating projection at $i$ is therefore alternating at $j$ and killed by $1-\mathsf A_j$. This proves necessity and sufficiency.

## 3. A quantitative version

Let $\rho_i$ be the reduction of $aa^*$ and $t_i=1-\lambda_1(\rho_i)-\lambda_2(\rho_i)$, with eigenvalues decreasing. Define $m=n-1$ and
$$
 B_n=\left(\prod_{r=1}^n r!\right)^2,\qquad
 L_m=\prod_{r=1}^m (2r)!(2r+1)! .
$$
For $n\ge2$ the following crude, dimension-independent estimate holds.
$$
                R(V)\ \ge\ \frac{2\min_i t_i}
                      {64\,m\,6^m n^3 B_n^2 L_m}.                 \tag{4}
$$
For qutrits the numerator is the minimum third eigenvalue of the one-site reductions of the trace-two plane projector. The small coefficient only serves to make the implication quantitative.

Take all covectors below to be independent standard complex Gaussians with identity covariance, except when a variable is explicitly repeated. We use the following comparison for the product of squared norms of vector-valued holomorphic polynomials, each homogeneous in each of the vector variables separately. The expectation of the product is at least the product of expectations, and is at most that product times $\prod_\ell D_\ell!$, where $D_\ell$ are the total degrees in each variable before squaring. For two scalar polynomials in one vector, the Gaussian squared norm is the symmetric coefficient norm squared times the degree factorial, by Gaussian contraction. The product coefficients are obtained by symmetrization. As in [explicit-thickness.md, Section 1](explicit-thickness.md), the within-group permutations give the product lower bound and all other contractions are nonnegative. For multiple variables each tuple of partial exchanges still gives a trace of two positive reductions on all exchanged slots together. The upper bound uses that symmetrization is a contraction. Iteration and summation over scalar components give the stated version.

### Step 1. Some one-site contractions have appreciable area

Let $A(z)=(f(z),g(z))$ for a full tuple, and let $H_i=\mathbb E\|u(z)\wedge v(z)\|^2$ for the tuple omitting $i$ in Section 2. Start with an independent tuple $z$ and end at $w$, replacing coordinates in order. Call the successive output rows $A_0,\ldots,A_n$. By $\rho_Q=I/2$,
$$
 \mathbb E\|A_s\|^2=1,\quad
 \mathbb E|\det(A_0,A_n)|^2=1/2,\quad
 \mathbb E|\det(A_{i-1},A_i)|^2=2H_i.
$$
For the last identity integrate first over the two independent choices at site $i$, which contracts the two-by-two minors twice. The absolute determinant divided by the vector norms is the operator distance between the corresponding line projections. The triangle inequality and scalar Cauchy–Schwarz therefore give
$$
 |\det(A_0,A_n)|^2\prod_{s=1}^{n-1}\|A_s\|^2
 \le n\sum_{i=1}^n|\det(A_{i-1},A_i)|^2
                   \prod_{s\ne i-1,i}\|A_s\|^2 .
$$
In the right products $s$ ranges from 0 to $n$. The inputs at site $l$ appear $l$ and $n+1-l$ times. The comparison gives $1/2\le2n B_n\sum H_i$. In particular
$$
                         \sum_i H_i^2\ge 1/(16 n^3 B_n^2).         \tag{5}
$$

### Step 2. Variation of the two-plane

Fix $i$ with $H_i>0$. Use a similar path through the remaining $m$ sites and write $U_s$ for the local matrix after $s$ replacements, $h_s$ for the exterior product of its columns, and $\Pi_s$ for its range projection. These matrices have full column rank almost surely. Define
$$
        G_{rs}=\sum_{k=1}^2\|h_r\wedge U_s[:,k]\|^2
                    =\|h_r\|^2\|(I-\Pi_r)U_s\|_F^2 .
$$
For two projections of the same rank, $\|\Pi_r-\Pi_s\|_{\rm op}=\|(I-\Pi_r)\Pi_s\|_{\rm op}$, as seen by singular value decomposition of the overlap of orthonormal bases. The smaller singular value of $U_s$ is at least $\|h_s\|/\|U_s\|_F$. Therefore
$$
         \|\Pi_r-\Pi_s\|_{\rm op}\le
        \frac{\sqrt{G_{rs}}\|U_s\|_F}{\|h_r\|\|h_s\|}.
$$
Telescope the projection differences and use Cauchy–Schwarz to obtain
$$
 G_{0m}\prod_{l=1}^m\|h_l\|^2
 \le m\sum_{s=1}^m G_{s-1,s}\|U_s\|_F^2\|U_m\|_F^2
                        \prod_{0\le l\le m,\ l\ne s-1,s}\|h_l\|^2.  \tag{6}
$$
Independence of the endpoint matrices gives $\mathbb E G_{0m}\ge t_i H_i$, since $\mathbb E U_m U_m^*=\rho_i$. Also $\mathbb E\|U_s\|_F^2=1$. Both sides of (6) have the degrees of two appearances at every step and one additional appearance at step $m$, before squaring. The variable pair at the $l$-th replaced site has degrees $2l$ and $2(m+1-l)+1$. The polynomial comparison, followed by division by $H_i^{m-1}$, gives
$$
                t_i H_i^2\le m L_m\sum_{s=1}^m\mathbb E G_{s-1,s}.
$$

If step $s$ replaces site $j$, then $\mathbb E G_{s-1,s}\le 2\cdot6^m R_{ij}$. Indeed the squared norm of the wedge of three vectors is six times the squared norm of their orthogonal alternating projection. Gaussian contraction at every site besides $i,j$ gives $6\mathsf S_l$. At $j$ it gives twice the projection symmetric in the first two slots, bounded above after removal of the factor two by $I-\mathsf A_j$. The sum over the third qubit label, with the first two labels fixed and distinct, is a subprojection of identity. The product of factors is $6\cdot6^{n-2}\cdot2$. The same inequality $t_i H_i^2\le 2m L_m6^m\sum_{j\ne i}R_{ij}$ is immediate for $H_i=0$. Sum and use (5) to obtain (4).

## 4. Scope

Vanishing in (1) restricts a single plane. It has not been shown that $q_4(C)=0$ implies this vanishing. A bound $q_4(C)\ge c\|C\|_F^2 R(V)$ for any $c>0$ would already prove the unrestricted endpoint. Unlike the isolated three-site alternation without the symmetric spectator projections, (1) vanishes on spin-wedge zeros even if the spectator vector has three or more entangled sites.


## 5. Checks

The NumPy regression in check_conditional.py compares (1) on two to four qutrit sites with an isolated alternation using $1-\mathsf A_l$ at all the other sites. On the chosen four-site plane with one active qubit and three entangled spectator qutrits, (1) was below $10^{-32}$ while the latter expression was about $0.05935$. All perturbed frames had positive values in (1). These are numerical checks of the distinction, not inputs to the proof. See check_conditional.log.
