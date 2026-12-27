# A singular-value restriction on an unrestricted qutrit Werner counterexample

**Scope.** The following is a necessary condition on a global optimizer at any number of copies. It leaves the case of a strict singular-value gap open. We also give a sufficient condition for nonnegativity that applies to arbitrary copy counts and has an explicit equality case. All spaces and matrices can be complex.

Write $H_n=(\mathbb C^3)^{\otimes n}$, $0<t\le1/2$, and use the Frobenius inner product, conjugate-linear in the first entry. Set
$$
 {\cal M}_t=(\mathrm{id}-t\,\operatorname{Tr}(\cdot)I)^{\otimes n},
 \quad q_t(C)=\langle C,{\cal M}_t C\rangle,\quad
 {\cal A}_t=\mathrm{id}-{\cal M}_t .
$$
These are the usual partial-trace coordinates for the Werner parameter $\alpha=-t$. Local supports of a vector are the ranges of its one-site reduced density matrices. The swap on a pair of qutrits is $F$, and $P_t=I-tF$. In particular
$$
 q_t(yz^*)=\langle y\otimes z,P_t^{\otimes n}(y\otimes z)\rangle
 \ \ge\ (1-t)^n\|y\|^2\|z\|^2.                         \tag{1}
$$

## 1. A product-vector bound with rigidity

At each of $r$ sites choose an orthogonal splitting into nonzero subspaces $U_j,V_j$, allowing either orientation of the line and plane independently. Put $U=\bigotimes_j U_j,\ V=\bigotimes_j V_j$. Then
$$
 q_t(yz^*)\ \ge\ \|\Pi_U y\|^2\|\Pi_V z\|^2.               \tag{2}
$$
At $t=1/2$, for nonzero $y,z$, equality holds exactly when $y\in U,\ z\in V$. Neither vector has to be a product across sites.

**Proof.** First take $t=1/2$ and write $P=P_{1/2}$. Work in site-adapted orthonormal bases. On one site take $U_j=\mathbb Ce_0$, $V_j=e_0^\perp$ and define
$$
 Q_j=\Pi_{U_j}\otimes\Pi_{V_j},\qquad
 K_j^\Gamma=Q_j+\tfrac12|\eta\rangle\langle\eta|,\qquad
 \eta=|00\rangle-|11\rangle-|22\rangle ,
$$
where $\Gamma$ transposes the second tensor factor. Interchange the two factors for the opposite orientation. This is the one-site matrix used in the [pair-product proof](../draft.md), now applied with a different choice of the fixed side at each site.

One has $P-K_j\succeq0,\ P+K_j\succ0$. In the displayed orientation the two matrices on $00$ are 0 and 1. On the span of $0a,a0$, $a=1,2$, they are $\operatorname{diag}(0,1)$ and $\left(\begin{smallmatrix}2&-1\\-1&1\end{smallmatrix}\right)$. On $V_j\otimes V_j$ they are $I-F$ and $I$. The eigenvalues of $P^{-1/2}K_jP^{-1/2}$ therefore belong to $(-1,1]$. Tensoring gives
$$
 P^{\otimes r}\succeq \bigotimes_j K_j,\qquad
 \ker(P^{\otimes r}-\bigotimes_j K_j)=\bigotimes_j\ker(P-K_j).
$$
Indeed a product of these eigenvalues is one only if each is one, and the congruences by $P^{-1/2}$ respect tensor products. On a product across the two parties we may transpose the whole second party and conjugate $z$. Since $\bigotimes_j K_j^\Gamma\succeq\bigotimes_j Q_j$, (2) follows.

For equality, the local support of $y\otimes z$ at the paired site must lie in $\ker(P-K_j)$. This support is $L_j(y)\otimes L_j(z)$ with $L_j$ the one-site support. In the displayed orientation either $L_j(y)\subseteq\mathbb Ce_0$, or $L_j(z)=\mathbb Cv\subseteq V_j$ and $L_j(y)\subseteq\operatorname{span}\{e_0,v\}$. To see this, the kernel excludes $V_j\otimes e_0$, and the components in $V_j\otimes V_j$ must be symmetric. In the latter case any nonzero $V_j$-component of the first vector must be parallel to every vector on the second side. In the opposite orientation exchange these conclusions.

On each of these allowed product subspaces, with the second side conjugated, the compression of $K_j^\Gamma$ equals the compression of $Q_j+(I-Q_j)/2$. This follows by projecting $\eta$ onto $e_0\otimes\mathbb C^3$, or onto $\operatorname{span}\{e_0,v\}\otimes\mathbb C\bar v$, where it becomes $e_0\otimes e_0$ or $-v\otimes\bar v$, respectively. The formula after exchanging the sides follows in the same manner. The tensor of these larger operators exceeds $\bigotimes_j Q_j$ by at least $2^{-r}(I-\bigotimes_j Q_j)$. Equality forces $y\in U,z\in V$. Conversely these vectors attain equality, since every nonidentity swap product has zero expectation. This proves rigidity.

For smaller $t$ expand $P_t=(1-2t)I+2tP$. At the identity slots take matrix elements in a product basis and apply the endpoint bound on the surviving slots. This gives the expectation of the corresponding product of $Q_j$'s with identities elsewhere, which dominates the full product of $Q_j$'s. The weights sum to one. The empty product case is immediate. $\square$

## 2. A rank-two exclusion

Let $D=uv^*,\ R=yz^*$ be Frobenius-orthogonal rank-one matrices of unit norm, with unit vector factors. Suppose that at all sites except possibly one site $i$ the local supports of $u$ and $v$ are orthogonal. There is no restriction on $y,z$ beyond the stated orthogonality of the matrices. Then
$$
 |\langle R,{\cal M}_t D\rangle|\ \le\
 \frac{t}{1-t}\sqrt{q_t(R)q_t(D)}.                         \tag{3}
$$
Thus $q_t(aD+bR)\ge0$, strictly for nonzero combinations if $t<1/2$. In particular one can apply this test to either singular dyad in an SVD. It also applies whenever a unit vector $u$ in the range has the required support orthogonality to $C^*u$, by splitting $C=uu^*C+(I-uu^*)C$.

**Proof.** Enlarge the spectator supports to the splittings in (2). The trace of $D$ over each spectator is zero, so
$$
 T=\operatorname{Tr}_iD,\quad {\cal M}_tD=D-tI_i\otimes T,\quad
 q_t(D)=1-t\|T\|_F^2\ge1-t.
$$
Indeed $\|T\|_F^2=\operatorname{Tr}(\rho_i^u\rho_i^v)\le1$, where the two density matrices are the one-site marginals. Write $p=\|(I_i\otimes\Pi_U)y\|,\ h=\|(I_i\otimes\Pi_V)z\|$. Then $T=\Pi_U T\Pi_V$, and the left side of (3) is at most $t\|T\|_{\rm op}ph\le tph$. Also $P_t\ge(1-t)I$ at the distinguished site. Applying (2) to each spectator slice of $y,z$ gives $q_t(R)\ge(1-t)p^2h^2$. This proves (3). In fact the resulting lower bound is
$$
 q_t(aD+bR)\ge\frac{1-2t}{1-t}\bigl(|a|^2 q_t(D)+|b|^2 q_t(R)\bigr).
$$

**Endpoint equality.** For a nonzero combination, equality $q_{1/2}(aD+bR)=0$ forces, up to a nonzero scalar,
$$
             C=\Pi_L\otimes xy^*,                          \tag{4}
$$
where $L$ is a two-dimensional plane at $i$, and $x,y$ are unit spectator vectors whose local supports are orthogonal at every spectator. Conversely every such matrix is a zero. Here and below the tensor factors may be reordered.

Indeed the two terms have strictly positive individual values, so equality forces $abph\ne0$ and equality throughout the bounds in (3). In particular $\|T\|_F=1$, which forces $u,v$ to factor with the same unit vector at $i$, up to phase. Thus $D=|e\rangle\langle e|\otimes xy^*$. Equality in $P_{1/2}\ge I/2$ at $i$, with the other factors positive definite, forces the local support of $y_{\rm old}\otimes z_{\rm old}$ of the second dyad to be symmetric at $i$. Thus $R=|f\rangle\langle f|\otimes x'y'^*$. By (2) and its equality case, $x'\in U,\ y'\in V$, hence $p=h=1$. Equality in the operator-norm bound forces $x',y'$ to be parallel to $x,y$ respectively. Now $D\perp R$ gives $e\perp f$. Absorb the phases into $a,b$. The remaining expression is $\tfrac12|a-b|^2$, so the coefficients are equal. This proves (4). $\square$

## 3. A strict gap at an unrestricted violating optimizer

Define
$$
 \beta=\max_{\|C\|_F=1,\ \operatorname{rank}C\le2}
               \langle C,{\cal A}_t C\rangle .
$$
The maximum exists by compactness, and $1-\beta$ is the corresponding minimum of $q_t$.

**Theorem.** Suppose $\beta\ge1$ and let $C$ be any maximizing matrix. Write $X={\cal A}_t C$, with singular values $s_1\ge s_2\ge s_3\ge\cdots$. Then
$$
             s_2>s_3                                       \tag{5}
$$
unless $t=1/2,\ \beta=1$, and $C$ has form (4). Thus every global negative minimum, and every first zero at $t<1/2$, must have the strict gap. No lower-copy assumption is needed.

**Proof.** On tensor products of scalar and traceless one-site matrices the eigenvalues of ${\cal M}_t$ are $(1-3t)^j$, where $j$ counts scalar factors. Thus ${\cal A}_t\succeq0$, and its kernel consists exactly of matrices whose every single-site partial trace vanishes. By Cauchy–Schwarz in this seminorm, for any rank-at-most-two unit matrix $D$,
$$
 |\langle D,X\rangle|\le
       \sqrt{\langle D,{\cal A}_t D\rangle\beta}\le\beta .
$$
Equality is attained at $C$, so $(s_1^2+s_2^2)^{1/2}=\beta$ by singular-value truncation. In particular $C$ is a normalized top-two singular truncation of $X$. This also follows by projecting $X$ onto the range of $C$ and using ordinary Cauchy–Schwarz there. By (1), $C$ has rank two, and $s_2>0$.

Suppose $s_2=s_3$. Choose the singular vectors of $X$ adapted to the truncation $C$. Keep the first unit dyad $D_0$ fixed and take isometries $A,B:\mathbb C^2\to H_n$ whose columns are the second and third left and right singular vectors. Every unit $\xi\in\mathbb C^2$ gives another maximizing truncation
$$
 D_\xi=(A\xi)(B\xi)^*,\qquad C_\xi=(s_1D_0+s_2D_\xi)/\beta .
$$
Indeed $\langle C_\xi,X\rangle=\beta$, so the seminorm bound is saturated and ${\cal A}_t(C_\xi-C)=0$. All $\operatorname{Tr}_jD_\xi$ are therefore independent of the unit vector $\xi$. By complex polarization,
$$
 \operatorname{Tr}_j\big[(A\xi)(B\zeta)^*\big]
               =\langle\zeta,\xi\rangle T_j                 \tag{6}
$$
for all vectors $\xi,\zeta$, where $T_j$ is fixed. At least one $T_i$ is nonzero. Otherwise ${\cal A}_tD_\xi=0$ contradicts $\langle D_\xi,X\rangle=s_2>0$.

Flatten $A\xi,B\zeta$ at $i$ as matrices $U_\xi,V_\zeta$ with three columns, indexed by the local basis at $i$. Then $U_\xi V_\zeta^*=\langle\zeta,\xi\rangle T_i$. In particular their row spaces are orthogonal when $\xi\perp\zeta$. For a generic perpendicular pair, both matrices attain their respective maximum ranks. In detail, the exceptional lines in $\mathbb{CP}^1$ for each rank lie among the zeros of a nonzero maximal minor, a finite set. Taking orthogonal complements still gives a finite exceptional set. The sum of the two maximum ranks is thus at most three. One of the maximum ranks must be one.

If it is the first, the range of every $U_\xi$ for nonzero $\xi$ is the same line, namely the range of $T_i$, by (6) on the diagonal. Hence $A\xi=\alpha_\xi\otimes p$, with $p$ fixed and $\xi\mapsto\alpha_\xi$ an isometry at $i$. For $j\ne i$, the range of $T_j$ must lie in $\mathbb C\alpha_\xi\otimes H_{\rm rest}$ for every unit $\xi$. Two orthogonal choices show $T_j=0$. If the second maximum rank is one, apply the same argument to the adjoints.

Consequently $D_\xi$ has orthogonal local supports on all spectators. In fact, for a rank-one dyad, vanishing of a one-site partial trace means its two flattened row spaces are orthogonal, equivalently the local supports are orthogonal. Also $D_0\perp D_\xi$. Applying Section 2 to the original $C$ gives $1-\beta\ge0$, with equality possible only in the stated exception. For (4) at $t=1/2$, the transformed matrix is proportional to $I_i\otimes xy^*$ and does have a triple singular tie. $\square$

## Consequences and limits

The argument controls true maximizers, including those with arbitrary different range and co-range planes. A counterexample would have a uniquely determined rank-two truncation of its transformed matrix. Condition (5) concerns $s_2,s_3$ of the transform, and says nothing about equality of the two nonzero singular values of $C$ itself. The argument does not rule out a strict-gap optimizer. Proving its absence in the violating regime, or finding an exact negative example, remains necessary.

For the Werner partial-trace formulation see [Costa Rico](https://arxiv.org/abs/2310.05726) and [Tomar](https://hexagonmath.org/2611.00464v1). Singular-value reductions are known in the two-copy literature, for example [Song and Chen](https://arxiv.org/abs/2607.23416). Here the point is the rigidity of the tied truncations and the disjoint-support bound for arbitrary qutrit copy count. No priority claim is made.


## Reproduction

Run Python 3 with assertions enabled on [check_singular_gap.py](check_singular_gap.py). The standard-library checker verifies both local orientations by rational elimination, the compressed equality matrices, 18 deterministic integer tests of (3) and an exact tied example with a rationally rotated pair of singular vectors. The global statements follow from the arguments above. The example checks alone do not establish them.

