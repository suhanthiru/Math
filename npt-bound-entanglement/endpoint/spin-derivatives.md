# A 1,756-dimensional exact obstruction to full row rank

28 December 2026. This concerns the unrestricted four-copy endpoint calculation with five replicas. It identifies a subspace where a correction algorithm cannot be inverted. The number is a lower bound on the dimension of a common kernel, not a claim of an endpoint proof.

## 1. Statement

Use the five-slot convention of [five-replica-bound.md](five-replica-bound.md). Work on real symmetric, locally unitary invariant matrices, also averaged over the four physical site permutations, on the symmetric first four complete slots and an arbitrary last slot. Let $X(a,b)=|a^4b\rangle\langle a^4b|$. In each of the five whole-slot transpose charts, including no transpose, let $P_i$ project away from the linear span of the corresponding spin-zero kets, with all local unitary changes of basis included. In the transposed slots conjugate the ket components. Here the span includes the all-active qubit branch with $a_Q=I/2$ in pure-state marginal notation. It can also include the other spin branches.

Consider the linear equations on $Y$ given by
$$
 P_i\,\Gamma_i(Y)\,P_i=0\quad (0\le i\le4),\qquad
 GY=D_a(W)Y=D_b(W)Y=0,                                                \tag{1}
$$
where $\Gamma_i$ denotes the indicated permutation and whole-slot transpose. The $D$ equations are full matrices, with no symmetrization imposed on their outputs. The scale on the partial traces is immaterial.

**Theorem.** The joint kernel in (1) has real dimension at least 1756 already in the sector in which every physical five-slot partition has at most two rows. With the two Euler equations omitted the lower bound is 1964. The twirled all-active spin projectors themselves span a 287-dimensional space.

The lower bounds come from first derivatives of the product projectors at spin zeros. For every derivative the ket in each chart at the base point is in the kernel of the chart projection. Differentiating the projector gives a sum of two terms, each killed on at least one side. Thus **every** such derivative satisfies all five Gram equations before and after twirling. Twirling here includes taking the real part, so it can be applied to derivatives along real parameter curves.

## 2. Moving to qubits

Let $H=(\mathbb C^2)^{\otimes4}\otimes Q$, $Q=\mathbb C^2$, and use the standard embeddings of the four physical qubits. Write $\Theta x=J\bar x,\ J=E^{\otimes5}$ with $E=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. Take
$$
                     a=x,\qquad b=\Theta(x+\tau z)
$$
with $\tau$ real, $z\in H$ arbitrary, and the two columns of $x$ orthogonal with equal nonzero norms. Overall normalization does not change the linear span. In particular $GY=0$ for the derivative, since $a$ stays fixed.

It suffices to count moments before embedding and twirling in qutrits. The locally invariant algebra on the qubit tensors is spanned by products of local slot permutations by Schur–Weyl duality. Every such operator is the restriction of the identical product on qutrits. Taking real symmetric parts, averaging over the physical site permutations, and compressing the first four slots to symmetric tensors preserves this lifting property. Thus the dual operation of embedding and twirling is injective on the qubit moments. Partitions with a third row are absent, since alternation of three indices in a physical qubit vanishes.

On the qubit moment space transpose the entire last slot and conjugate that slot by the inverse spin matrix. This is a real linear isomorphism carrying the projectors to those of $x^4(x+\tau z)$. It preserves the invariant algebra since the spin matrix intertwines the conjugate and original $SU(2)$ actions on each local qubit. The group relevant to the qubit problem is
$$
                  \mathcal G=(SU(2)^4\rtimes S_4)\times SU(2)_Q .
$$
Scalar unitary phases cancel. The target for the fully symmetric ket is $\operatorname{Sym}^5 H$, inside $\operatorname{Sym}^4 H\otimes H$.

## 3. Dimensions of polynomial spaces

Treat $x$ and $y=\bar x$ as independent variables. The constraints on the columns of $x$ are the three components of
$$
                   m(x,y)=y^T x-\tfrac12\operatorname{Tr}(y^T x) I_2,
$$
in matrix notation with 16 rows and two columns. The ideal $I=(m)$ is a reduced complete intersection and gives all polynomial relations on the specified real form. Here is one justification. Over full-column-rank $x$ the three equations are independent linear equations in $y$, giving a smooth irreducible bundle. The complement in the ambient space has codimension 15, greater than the number of equations, so cannot contain another component. Height three gives a regular sequence in the polynomial ring, and the complete intersection has no embedded components. Generic smoothness then gives reducedness. The fixed locus $y=\bar x$ contains a smooth point of this bundle, for example the first two coordinate vectors. In local real coordinates the three independent Hermitian equations have real codimension three. The fixed locus has full real dimension in the sense of a real form of the complex variety and is Zariski dense by local analytic continuation.

Let $V_d$ be the invariant bidegree $(d,d)$ polynomials modulo $I$. Write $v_d^+,v_d^-$ for the dimensions under interchange of $x,y$, with the variables identified in the usual real bases. Let $U_d$ consist of invariant polynomials of degrees $(d,d-1,1)$ in $x,y,\bar z$, also modulo $I$. Write $u_d=\dim U_d$. The dimensions are complex dimensions, equivalently real dimensions for coefficients real in the tensor bases. Conjugating coefficients preserves all these spaces since complex conjugation normalizes the unitary groups and the ideal is real.

The following table is from exact rational character sums, specified below.
$$
 \begin{array}{c|rrr}
 d &v_d^+&v_d^-&u_d\\\hline
 1&1&0&1\\
 2&4&0&4\\
 3&10&1&26\\
 4&64&15&219\\
 5&287&167&2131
 \end{array}
$$

In the unconstrained spaces write $\chi_j(g)=\operatorname{Tr}\operatorname{Sym}^j(g|_H)$, $\chi_0=1$. For $0\le i\le3$ let $\theta_i=1$ at $i=0,3$ and the qubit adjoint character at $i=1,2$. These are the characters of the exterior powers of the three constraint components. The Koszul resolution and exactness of compact group averaging give
$$
 \begin{split}
 v_d^++v_d^-&=\sum_i(-1)^i\int_{\mathcal G}\theta_i(g)\chi_{d-i}(g)^2\,dg,\\
 u_d&=\sum_i(-1)^i\int_{\mathcal G}\theta_i(g)
             \chi_{d-i}(g)\chi_{d-i-1}(g)\chi_1(g)\,dg,\\
 v_d^+-v_d^-&=\sum_i(-1)^{5(d-i)}\int_{\mathcal G}\theta_i(g)\chi_{d-i}(g^2)\,dg .
 \end{split}                                                         \tag{2}
$$
Omit negative degrees. For the last identity identify $y$ with $Jy$. On invariants interchange becomes $(x,Jy)\mapsto(Jy,-x)$, by applying a common $J$. This operation negates the constraint triple, as its physical pairing is the product of four alternating pairings and its qubit pairing is symmetric. The factor $(-1)^i$ on the exterior power cancels the Koszul sign. The trace of interchange of two copies after applying a common operator is the trace of its square. The sign on the second vector supplies $(-1)^{5(d-i)}$.

For clarity, the integrals are finite sums. For a partition $\lambda$ use $z_\lambda=\prod_j j^{m_j}m_j!$ with $m_j$ the part multiplicities. Expand $\chi_d$ as the sum of $\prod_{m\in\lambda}\operatorname{Tr}(g^m|_H)/z_\lambda$ over partitions of $d$. Average the physical cycle types $\nu\vdash4$ with weights $1/z_\nu$. For a cycle of length $l$ the local contribution to the trace of $g^m$ is
$$
                 (t^{m/h}+t^{-m/h})^h,\qquad h=\gcd(l,m),
$$
where $t,t^{-1}$ are eigenvalues of the product of the $SU(2)$ elements around the cycle. This follows by tracing the cycles of its $m$-th power. The product around each cycle has independent Haar distribution. Use a separate variable for each cycle and the qubit. The integral in each variable is the constant coefficient minus the coefficient at exponent two. With the adjoint character included it is the coefficient at exponent two minus that at four before multiplying by that character. This follows from the $SU(2)$ characters $t^j+t^{j-2}+\cdots+t^{-j}$.

## 4. Counting the derivatives and the Euler tests

For an invariant real symmetric operator $M$ on $\operatorname{Sym}^4 H\otimes H$ the derivative pairing is twice the real part of
$$
                       p=(y^4\otimes\bar z)^T M x^5 .
$$
The real part does not lose a dimension, since $z$ and $iz$ can both be tested. Before taking the quotient by $I$, these polynomials are exactly the invariant covariants whose evaluation at $\bar z=y$ is symmetric under $x,y$ interchange. Indeed prescribing the columns on the fully symmetric subspace extends to a real symmetric matrix precisely when the compression there is symmetric. Extend using the transpose on the other cross block and zero on the remaining diagonal block. Invariance is preserved.

The same description holds modulo $I$. If the skew part of the evaluation vanishes modulo $I$, write that skew part as a sum of constraint components times bidegree $(4,4)$ coefficients. Polarize one $y$ in the coefficients alone to an independent $\bar z$, averaging the four choices, and average the result over the group. This gives a covariant still in $I$ evaluating to the prescribed skew part. Subtract it before extending. Evaluation onto $V_5$ is itself surjective by polarizing one $y$ in any invariant lift. Thus the derivative span has dimension
$$
                             u_5-v_5^-=1964 .
$$
For the spin projectors alone the same symmetric extension argument on the fully symmetric subspace gives $v_5^+=287$.

For the Euler constraints restrict to qubits and use $g=\Theta^{-1}b$. By rotating the traceless projection at each selected site as in [row-certificate.md](row-certificate.md), the form becomes
$$
 q_4(AB^*)=\langle a\otimes g,T(a\otimes g)\rangle,\qquad
       T=(I-F_Q)\prod_{i=1}^4\frac{I+F_i}{2} ,
$$
where each physical factor includes its own divisor 2. The operator annihilates the symmetric pair $x\otimes x$. Put $L_x z=(\langle x|\otimes I)T(x\otimes z)$. Differentiating the two contracted gradients at $a=g=x,\ \dot a=0,\ \dot g=z$ gives $-L_x z,L_x z$ in these coordinates. Indeed $T$ has range alternating under the full slot interchange, and the term differentiating a contracted covector has $T(x\otimes x)=0$. In the original $b$ coordinates the second derivative vector is $\Theta L_x z$. The same qubit calculation applies to the full gradients as the operator $W$ is made of swaps, preserving the tensor product of the fixed common qubit planes.

In each output $D_a(W)X,D_b(W)X$ one of the remaining four ket or bra letters is replaced by a gradient, with the other seven letters unchanged. This is immediate by tracing the last factor in the right-product convention of [five-replica-bound.md](five-replica-bound.md). At a spin zero both gradients vanish, so a derivative only replaces a gradient by its derivative. Inserting $b=\Theta x$ shows that all derivative scalar tests are real parts of covariants in $U_4$ evaluated at $z'=L_x z$, after complex conjugating a whole expression when necessary. Indeed the seven other letters supply four $x$'s and three $y$'s when the replacement is $\bar z'$. Real invariant coefficients suffice by averaging, since the tested outputs are real after the same twirl.

At least $\dim V_3=11$ of these $u_4=219$ covariants vanish on this substitution. They are the elements of $V_3$ multiplied by $\langle z',x\rangle$, since $L_xx=0$ and $L_x$ is Hermitian. Multiplication is injective before substitution because the coordinate ring is a domain and the new letter is free. Hence the two Euler outputs together have rank at most $219-11=208$ on the derivative span. This proves the lower bound $1964-208=1756$.

## 5. Checks and limitations

Run the standard-library script hilbert_spin5.py for (2). Its exact checks are in hilbert_spin5.log. The dimension is a lower bound. Other active sets and combinations of sectors remain to be analyzed.
