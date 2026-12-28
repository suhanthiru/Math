# An obstruction to a determinant test for four-copy Werner distillability

28 December 2026. The obstruction applies at all copy counts $n\ge3$ and all $49/100\le t=-\alpha\le1/2$. It concerns a particular relaxation with four distinct vector factors. It does not assert a negative physical example.

## Result

Let $\mathcal H=(\mathbb C^3)^{\otimes n}$. For $u\perp x$ and $v\perp y$ take $U=uv^*, V=xy^*$. Denote the Werner partial-trace form by $q$ and its polarization, conjugate-linear first, by $b$. Every rank-at-most-two input is a linear combination of such an orthogonal pair of rank-one matrices, by SVD. Since each nonzero rank-one value is positive, the rank-two test is equivalent to
$$
 D=q(U)q(V)-|b(U,V)|^2\ge0.
$$
Write $D$ as an expectation on the four vector slots $u,x,v,y$. Average the corresponding pure product moment over local unitaries, permutations of the sites, the Klein group on four slots, and complex conjugation. Relax it to a matrix subject to all the following constraints.

* The averaging symmetries.
* Positive semidefiniteness under **every** partial transpose on subsets of the four whole vector slots, including the empty subset.
* The linear identities from orthogonality of each pair, defined below.

We call the unnormalized cone of these matrices $\mathcal C_n$. We give $2n-1$ further scalar equations necessary at a first zero, obtained from mixed derivatives of the determinant.

**Theorem.** The linear map from $\mathcal C_n$ to the determinant and those $2n-1$ derivative values is onto $\mathbb R^{2n}$, throughout the stated interval. On the trace-one section the image contains an open neighborhood of zero. In particular the relaxation allows a strictly negative determinant even with the mixed equations set to zero. It cannot exclude a first zero in the remaining unrestricted four-copy interval. The three-copy case gives a control, since the actual three-copy inequality is [known](https://hexagonmath.org/2611.00464v1).

The theorem addresses the specific four-distinct-vector relaxation here. It makes no claim about other moment systems, including ones with repeated vector letters and a column qubit.

## The equation rows

Number the four slots $0,1,2,3$. At one physical site let $F_{ij}$ be a swap and $\Phi_{ij}=F_{ij}^{\Gamma_j}$ the unnormalized maximally entangled projector. Superscript $\Gamma_j$ means partial transpose of slot $j$. Define
$$
 A=[(I-tF_{02})(I-tF_{13})]^{\otimes n},\quad
 S=F_{01}^{\otimes n},\quad T=F_{23}^{\otimes n},\quad R=A-SAT.
$$
Contracting $R$ on $u\otimes x\otimes v\otimes y$ gives $D$, by the swap formula for squared partial traces. For a set $J$ of physical sites define
$$
 R^S_J=F_{01,J}R,\qquad
 R^H_J=\big[\Phi_{03,J}R^{\Gamma_3}\big]^{\Gamma_3},
$$
using identities on sites outside $J$. Write $s_j,h_j$ for the averaged traces against a matrix in the cone at $|J|=j$, with $s_0=h_0=D$. They are real. One has $s_n=0$ identically, since $SR=-RT$, $R=R^*$, and exchange of the two pairs interchanges $S,T$ and preserves $R$. We use the rows
$$
              D,\quad s_1,\ldots,s_{n-1},\quad h_1,\ldots,h_n.
$$

At a critical zero $q(U+rV)=0$ with nonzero real $r$, any tangent variations $U',V'$ of the individual rank-one terms satisfy
$$
 b(U',U)+r b(U',V)=0,\qquad b(V',U)+r b(V',V)=0.
$$
For a first zero of the minimum these variations are permitted without preserving the chosen SVD, since rank at most two is automatic. Complex variations give the full equations. Thus
$$
 b(U',U)b(V',V)-b(U',V)b(V',U)=0.
$$
This is the mixed derivative of $D$ in the bra of each of the two rank-one terms. Vary the $u,x$ bra entries and contract the resulting zero tensor against a partial swap to obtain the $s_j$. Vary the $u,\bar y$ bra entries instead, so $y$ appears without complex conjugation in the derivative. After transposing slot 3 the corresponding contraction is by $\Phi_{03,J}$, giving $h_j$. The same argument applies after exchanging the terms or taking adjoints. Hence all the rows vanish on the twirled critical input. The unitary symmetry used here is the same unitary on all four vector slots at each site, chosen independently across sites.

More explicitly, the Klein permutations are the identity and $(01)(23),(02)(13),(03)(12)$. For local slot permutations $P_{\pi}$ acting by inverse index order, the orthogonality equations require
$$
 \operatorname{Tr}\!\left[(\bigotimes_i P_{\pi_i})^* X\right]=0
 \quad\text{if all }\pi_i\text{ contain the same directed edge }0\to1,\;1\to0,\;2\to3\text{ or }3\to2.
$$
Such an edge contracts one whole zero inner product. It suffices to check $0\to1$ and nondecreasing triples at three sites.

## Three sites by an exact affine family

[det_path.json.gz](det_path.json.gz) contains two integer coefficient arrays. They give $X_0,X_1$ in the products of the local permutation basis, constant on 539 orbits under the symmetries above. Linear dependence in this basis is harmless. With $z=100(1/2-t)$, take
$$
                    X(t)=(1-z)X_0+zX_1.
$$
The trace is positive and both endpoints satisfy orthogonality. Each of the six row values has degree at most seven in $t$. [verify_det_path.py](verify_det_path.py) verifies all of them at eight distinct integers, hence as identities. This interpolation does not assume physical positivity at the interpolation nodes. Positive semidefiniteness follows on the desired interval by convexity.

For each partial transpose, both endpoint matrices are strictly positive on the support of the corresponding transpose of
$$
                  Z=(27I-S)(27I-T)
$$
and have exactly the same kernel as that transpose. In fact $Z$ is proportional to the average of independent Haar orthonormal pairs $u,x$ and $v,y$ in dimension 27. For one pair the average is a linear combination of $I,F$, with unit trace and zero swap expectation. Thus every orthogonal-pair product, including every symmetry average of one, has support after each transpose inside the support of the corresponding transpose of $Z$. This also follows directly from the kernel of $27I-\Phi$ on a transposed pair.

For clarity, here are details on the exact matrix checks. The one-site permutation span after a specified partial transpose is a unital real matrix algebra closed under transpose. The pairing diagrams multiply by joining their lines, each closed loop contributing a factor of three. Equivalently transpose the commutation relation for the ordinary unitary action on the selected slots and apply Schur–Weyl duality to identify this span with the commutant of the mixed action. The local code builds integer invariant subspaces and checks their invariance on each of the 24 operators. The full one-site span has rank 23 and the direct sum of the restricted matrices also has rank 23. Thus restriction is a faithful representation of the algebra. The orthogonal complements are invariant too, since the span is closed under transpose. Tensor products of these faithful representations remain faithful. Positivity and support are detected by them, since spectral projections are polynomials in real symmetric matrices. Integer basis columns need not be orthonormal for a congruence check of positivity or common kernels.

Five transposition choices suffice by Klein symmetry and full transpose. Sorting the three local block labels by site permutations leaves 145 blocks per endpoint. The check uses the coefficients of $\det(xI+G)$ for each symmetric integer compression $G$. They must all be nonnegative, excluding positive real roots, and the order at zero gives the nullity. The nullity matches the explicit kernel from $Z$, on which the compressed matrix must vanish. All 290 tests passed with total nullity 36.

Six physical products give independent images for every $t$ in the interval. [det_span.py](det_span.py) constructs them using coordinate vectors. It sums each row over subsets and the four Klein permutations, which only rescales rows. With $t=(49+x)/100$ the six-by-six determinant has degree at most 36. All 37 coefficients in the basis $x^j(1-x)^{36-j}$ are strictly positive by exact interpolation. Thus arbitrary sufficiently small signed combinations of these six product moments can be added to $X(t)$ while preserving all positive semidefinite conditions, thanks to the common-support check. The image contains a ball about zero and by scaling equals the entire space.

## Extension to every larger copy count

A convex cone with no nonzero nonnegative linear functional on its image has full image in finite dimensions. Indeed separation gives density, and points near the vertices of a simplex containing any desired point in its interior give exact inclusion by convexity. For trace-one normalization, choose preimages of the positive and negative coordinate vectors. Their traces are positive. Normalize each separately and take convex combinations.

Assume surjectivity at $n-1$, starting at three. Suppose a linear combination of the rows is nonnegative on $\mathcal C_n$. Use coefficients $a_0$ for $D$ and $a_j,b_j$ **per subset** for the $S,H$ tests of size $j>0$, taking $a_n=0$.

Append one site in a product vector of the four letters, then symmetrize. This maps the old cone into the new one. Orthogonality already holds on the old sites. Write $e,f$ for two orthogonal coordinate vectors. For $(e,e,e,e)$, the local factors of both terms of $R$ are $(1-t)^2$, the same for either kind of selected test. For $(e,e,f,f)$ both unselected factors and both $S$-selected factors are one, and both $H$-selected factors are zero. These rules are unchanged under the Klein permutations.

By the induction hypothesis all the inherited coefficients vanish except that of the identically zero full $S$ test. The second padding gives $b_j=0$ for $1\le j\le n-1$, $a_0+a_1=0$ and $a_j+a_{j+1}=0$ for $1\le j\le n-2$. The first padding now gives $b_n=0$ as well. Only a multiple of the alternating sum
$$
                    K_S=\sum_J(-1)^{|J|}s_{|J|}
$$
can remain. This takes both signs on physical products.

* A site $(e,f,f,e)$ followed by $n-1$ sites of type $(e,f,e,f)$ gives $K_S=(1-t)^{2(n-1)}>0$.
* Start with $(e,f,f,f)$, then $(e-2f,e-3f,e,f)$, followed by $n-2$ sites of type $(e,f,e,f)$. The two whole pairs are orthogonal. On this unnormalized product the Klein average gives
$$
 K_S=\frac{1-t}{2}\left[(1-6t+3t^2)(1-t)^{2(n-2)}+3t^2t^{2(n-2)}\right]<0,
$$
since $t\le1/2$ and $1-6t(1-t)<0$ here. The one-site polynomial identities and the two-site product factors are also checked by det_span.py.

This proves the induction. The obstruction uses feasible matrices in an outer approximation and leaves the unrestricted Werner endpoint unresolved.

## Replay

Use Python 3 with NumPy and python-flint and assertions enabled.

    python -B verify_det_path.py
    python -B det_span.py

The programs import [det_barrier.py](det_barrier.py) and [verify_det_barrier.py](verify_det_barrier.py). No optimizer is needed. The SHA-256 of the affine family is 40fc48db799428f31282da86b24228dc80202616e21e5268d00d09c4e58783ae. An optional separate endpoint check, run with python -B verify_det_barrier.py, uses four signed integral directions in det_direction.json.gz at the averaged spin zeros. Their derivative images have rank four and the remaining two rows modulo the full swap are alternating sums. Explicit product controls test their signs. The interval proof does not depend on those directions.
