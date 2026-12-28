# If all conditional three-copy forms are singular, four copies are nonnegative

28 December 2026. This note uses the established three-copy endpoint and its [zero classification](zeros-three.md), the [one-site theorem](one-site.md), and the [classification of thin zeros](thin-zeros.md). These inputs are for complex rank at most two on qutrits. The new argument is analytic.

## 1. Result

Let $C=AB^*$ have rank two on four qutrits, with two columns in each factor. Distinguish a site and write the local rows as $A_i,B_i:\mathbb C^2\to H=(\mathbb C^3)^{\otimes3}$. For $x,y\in\mathbb C^3$ use the linear conventions
$$
 X(x)=\sum_i x_i A_i,\qquad Y(y)=\sum_i y_i B_i,\qquad
 h(x,y)=q_3(X(x)Y(y)^*)=y^*K(x)y=x^*L(y)x .
$$
The rest form is $q_m(U)=\sum_{J\subseteq[m]}(-1/2)^{|J|}\|\operatorname{Tr}_J U\|_F^2$, with polarization $b_m$ conjugate-linear in the first entry. Each $K(x),L(y)$ is a positive semidefinite Hermitian three-by-three matrix by the three-copy theorem. These forms only use actual blocks of $C$, so do not depend on the chosen factorization.

**Theorem.** Suppose at any one site that $\det K(x)$ vanishes identically in $x$, or that $\det L(y)$ vanishes identically in $y$. Then $q_4(C)\ge0$. If $q_4(C)=0$ here, $C$ has spin-wedge form (1) of [zeros-three.md](zeros-three.md).

In particular, any negative example needs a **positive definite conditional matrix for almost every local direction, on both sides at every site**. The same is true of any zero outside the spin-wedge family. A nonzero real polynomial has a zero set of measure zero and the determinant is homogeneous. For a finite test of identical vanishing, use $x=(1,z_1,z_2)$ and let the four real and imaginary coordinates of $z_1,z_2$ be nonnegative integers of sum at most six. There are 210 points. The determinant has total degree at most six, and the products of binomial polynomials of multi-index degree at most six give a triangular evaluation matrix with unit diagonal on this grid, ordered by total degree. This suffices on the dense chart and hence everywhere.

A separate sufficient condition is that **two distinct projective directions** $x_1,x_2$ have $\dim\ker K(x_i)\ge2$. The same conclusion and equality classification hold. The two sides may be interchanged.

The stronger [two-row argument](two-row.md) proves the single-direction version and gives the fixed-point reduction in Section 5. This companion retains the original numbering for the supporting calculations.

## 2. An aligned zero suffices

Assume $h(x,x)=0$ for some unit $x$. Choose a common basis having this row first, and use indices $0,1,2$. Put $X=C_{00}$, $U_j=C_{j0},\ V_j=C_{0j},\ R_j=C_{jj}$ for $j=1,2$, and
$$
 B_0=\sum_{j=1}^2(q_3(U_j)+q_3(V_j)),\qquad T=R_1+R_2.
$$
Here $X$ denotes the block, distinct from the frame map $X(x)$. Write $C'$ for the retained square of blocks with indices 1 and 2, padded by zeros. For a uniform fourth root of unity $w$ and $a>0$, the matrix
$$
                         X+a w U_j-a\bar w V_j-a^2 R_j
$$
has rank at most two, by compressing the row and column of $C$ separately. Averaging its three-copy form, dividing by $a^2$, using $q_3(X)=0$, and letting $a\downarrow0$ gives
$$
              2\operatorname{Re}b_3(X,T)\le B_0 .
$$
The single-site recursion and thin positivity now give
$$
          q_4(C)=q_4(C')+B_0-\operatorname{Re}b_3(X,T)
                   \ \ge\ q_4(C')+B_0/2\ \ge0.                    \tag{1}
$$

For the rest of the argument we can therefore use an aligned zero for nonnegativity. We also record why equality there is classified. By the previous thin and one-site theorems we may restrict throughout to the case in which both local supports have dimension three at every site, and neither plane contains a nonzero vector factored across a single-site cut. Then the row maps $x\mapsto X(x), y\mapsto Y(y)$ are injective. If (1) gives equality, $h(x,y)=h(y,x)=0$ for all $y$, since the conditional forms are PSD and their three diagonal entries vanish. Neither $X(x)$ nor $Y(x)$ can have rank one. For example, if $Y(x)$ had rank one, all $X(y)Y(x)^*$ would vanish by strict rank-one positivity. This contradicts the column rank of $A$.

We use the following consequence of the three-copy equality theory. For any two-column map $U$ of rank two, if $q_3(UV^*)=0$ with $V\ne0$, then both maps have rank two, and on a certain nonempty active set the active two-column factor of $U$ is fixed while its other factor is a single spectator vector. For fixed $U$ all such $V$, with zero included, form exactly the space
$$
                     \{\,\widehat P\otimes t:t\ \text{arbitrary}\,\}.\tag{2}
$$
Here $U=P\otimes s$ in embedded qubit coordinates on its essential sites, and $\widehat P=J\bar P E^T$ with the spin matrices of [spin-neighborhood.md](spin-neighborhood.md). This follows from the classification and the kernel calculation in Section 5 there, applicable to any full-rank basis of the plane. The essential sites are exactly those on which the ratio of the two column polynomials depends. Invertible changes of column basis preserve that set. Equivalently use the gcd argument to remove inessential sites and a common change of two-column coordinates to put $U$ in the formula. The spin identity in the chosen coordinates follows from $M E M^T=(\det M)E$ for two-by-two $M$. Applying the hat twice gives a nonzero scalar times the original array.

Consequently at equality in (1), the full list of $B_j$'s is $\widehat P$ times spectator vectors by (2). Applying the same statement to $Y(x)$ gives the entire list of $A_j$'s as $P$ times spectator vectors. The distinguished site joins the spectator systems in the resulting spin-wedge representation of $C$.

## 6. A fourth-moment inequality

For a fixed site let $Q$ have entries $Q_{ij,kl}=b_3(C_{ij},C_{kl})$. This matrix may be indefinite. Its restriction to a fixed first factor is positive semidefinite. For a standard complex Gaussian $x$,
$$
 \begin{aligned}
 D&=\mathbb E[(\operatorname{Tr}K(x))^2-\operatorname{Tr}K(x)^2]\\
  &=(\operatorname{Tr}Q)^2+\|\operatorname{Tr}_2Q\|_F^2
                    -\|\operatorname{Tr}_1 Q\|_F^2-\|Q\|_F^2\ \ge0. \tag{3}
 \end{aligned}
$$
Here the second trace in the expectation means $\operatorname{Tr}(K(x)^2)$. Conjugating the coefficient vector on the second site only transposes the restricted matrix. For the identity use $\mathbb E(xx^*)^{\otimes2}=I+F$. The positive integrand is twice the sum of the two-by-two principal minors. At $D=0$ all $K(x)$ have rank at most one. This gives the earlier sufficient condition and classifies equality. Conversely at a spin-wedge zero, for a spectator site every $K(x)=0$. At an active site a common qubit basis gives the two retained maps of Lemma 3 of spin-neighborhood.md. Every fixed linear combination of the two $A$ rows has a matching spin partner among the two $B$ rows and the third row is zero. This gives at least two independent null labels, including the third label. Thus $D=0$ for every site.

In the four-replica chart the test in (3) is represented on letters $a,a,b,b$ by
$$
 (I+F_{01})(I-F_{23})\quad\text{at the chosen site},\qquad
 (I-F_{02}/2)(I-F_{13}/2)\quad\text{at the other three},\qquad
 F_{02}F_{13}\quad\text{on }Q_{\rm label}.
$$
Here $F_{ij}$ exchanges replica slots. This follows by taking the product of two three-copy crossed forms and contracting the chosen local labels. Averaging over sites and over exchanging the factors preserves nonnegativity.  The resulting relaxation remains inconclusive on the unrestricted endpoint.


## 7. Regression checks

Run `python -B check_slice_kernels.py` with NumPy. The 40 trials use five Gaussian-integer pairs, all four distinguished sites and both orders of the factors. The code compares the direct 16-term expansion with the block recursion, checks all principal minors on the 210 directions, and checks (3) independently using product quadrature. For each complex component use zero with weight 4 and the four values $\pm1\pm i$ each with weight 1, dividing by 8. Its second and fourth absolute moments are 1 and 2, and the moments of unequal bidegree at most $(2,2)$ vanish.

The linear contractions in the check are exact Gaussian integers in binary64. Every entry of the four-copy input has modulus at most 8. A partial trace over $r$ sites multiplies this bound by at most $3^r$, and a dot product at $k\le4$ copies uses at most $3^{2(k-r)}$ entries. After adding absolute weights $3^k$ the Gram bound is $64\cdot 3^{3k}$. For the conditional evaluation at $k=3$, even the upper bound $9\cdot36$ on the sum of absolute coefficients leaves a bound below $2^{53}$. The squared norms, principal minors, determinants and expectations use unbounded Python integers. Results in check_slice_kernels.log are scaled by $16,64,8$ for $q_4,D,h(e_0,e_0)$. These checks illustrate the formulas. The proof is independent of the tests.
