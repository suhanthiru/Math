# 9 · Two samples per class suffice for the generic AdamW obstruction

**Theorem 9.** The [generic obstruction in Theorem 1](01-generic-obstruction.md) extends to AdamW at **n=2**, when both layers receive positive decay. Keep its beta assumptions, positive epsilon, constant step, bounded parameters and vanishing parameter increments. Batches can follow any sequence from a finite collection. For almost every jointly continuous input array, no cluster point has exact within-class equality and a nonzero hidden feature. The conclusion is simultaneous over initializations and batch sequences at fixed hyperparameters. In particular, under an eventual uniform positive margin, $\liminf R_t>0$.

Here and below the readout and hidden decays may be the same. The proof also works if they are distinct fixed positive numbers. The scale argument uses the readout equation. This separates its hypotheses from the hidden-layer argument for three or more examples.

## 9.1. Countability along almost every input ray

Use the two-sided moment argument in Theorem 1 to get a valid finite batch and binary mask at the cluster point. Write $a$ for any nonzero hidden row. For that pattern write Y for the p weighted sums from retained positive classes, Z for the q sums from retained zero classes, and D for the p within-positive differences. A retained class has positive total batch multiplicity after gating. As in Theorem 1, $p\ge1$ by the strictly negative inner product of the data gradient with any nonzero stationary row. The triple $(Y,Z,D)$ has jointly absolutely continuous coordinates under any input density, outside the exceptional rank cases discussed there.

For $f(u)=u/(|u|+\epsilon)$, the necessary conditions on this row are
$$
a=\lambda_A^{-1}f(Yu+Zv)\ne0,\qquad
Z^\top a=0,\quad D^\top a=0 .
$$
If $q\ge d$, the first orthogonality is generically impossible for a nonzero row. Otherwise fix Y and full-column-rank Z. The first orthogonality has invertible derivative in v since $f'>0$ continuously, and locally gives countably many $C^1$ charts with p free parameters u. In each chart the p remaining constraints have surjective derivative in D since $a\ne0$. Their joint incidence manifold has **exactly** the dimension of the D space. Project it onto D. The equal-dimensional case of Sard's theorem requires only $C^1$ regularity. For almost every D every preimage is regular, hence isolated by the inverse function theorem. A discrete subset in a second-countable manifold is countable. Equivalently one can include Y,Z as extra coordinates in both the manifold and the target of this projection.

There are finitely many masks, batches and assignments of retained positive or zero classes. Include also $a=0$. Thus for almost every input array X the necessary row candidates form a countable set. It follows that **all finite hidden matrices at fixed width** consistent with the necessary conditions also form a countable set.

For every $t>0$ the candidate set for tX is the very same set. The orthogonality constraints are unchanged, and the sum matrices acquire a common factor t absorbed by $(u,v)\mapsto(u/t,v/t)$. This statement concerns the candidate set, without imposing the readout equations. Polar coordinates or Fubini on the radial variable now give a countable common candidate set on almost every ray of the data space.

## 9.2. The readout excludes almost every scale

Fix such a ray X, one candidate hidden matrix A with a nonzero row, and one batch with its multiplicities. Write $h_i=[Ax_i]_+$, so the actual features at tX are $t h_i$. At a stationary state the readout satisfies
$$
P_W(W)=-\nabla_W L(t,W),\qquad
P_W(w)=\frac{\epsilon\lambda_W w}{1-\lambda_W|w|}.
$$
Here $L(t,W)$ is mean batch cross-entropy with logits $t W h_i$. The hidden equation uses the analogous $P_A$. All entries are interior to their respective boxes by the limiting AdamW identity. Euler's identity at any binary limiting masks gives the **radial balance**
$$
0<B_A=\sum_{ij} A_{ij}P_A(A_{ij})=\sum_{ij} W_{ij}P_W(W_{ij}) .
\tag{9.1}
$$
Both sums equal the batch descent residual dotted into the logits. A selected zero preactivation contributes zero to that inner product even if its limiting mask is one.

The absolute value in $P_W$ requires care. Fix any sign array $\sigma_{ij}\in\{-1,1\}$ and extend each coordinate by
$$
P^\sigma(w)=\frac{\epsilon\lambda_W w}{1-\sigma\lambda_W w}
\quad\text{on }\ \sigma w<1/\lambda_W .
$$
This agrees on the indicated sign, including zero. On the entire half-line the derivative is strictly positive. The primitive starting at zero is strictly convex, diverges logarithmically at the finite boundary and grows to infinity at least linearly at the infinite end. Hence
$$
L(t,W)+\sum_{ij}\int_0^{W_{ij}}P^{\sigma_{ij}}(r)\,dr
$$
has a unique interior minimizer $W_\sigma(t)$ for every real t. The loss is convex and real analytic in W, the Hessian of the full expression is positive definite, and the analytic implicit function theorem gives a real analytic minimizer locally at every t. Uniqueness patches these branches on the real line. In particular $W_\sigma(0)=0$. This extension is an analytical device. It does not assert that a physical readout keeps its signs as the inputs are rescaled.

For every stationary readout of the actual model at scale t choose its signs, breaking zero ties arbitrarily. It must equal $W_\sigma(t)$ by uniqueness, and (9.1) requires
$$
F_\sigma(t)=\sum_{ij}(W_\sigma(t))_{ij}
P^{\sigma_{ij}}\big((W_\sigma(t))_{ij}\big)-B_A=0 .
$$
The function is analytic and $F_\sigma(0)=-B_A<0$. Its positive roots form a discrete, hence countable, set. Taking the union over finitely many sign patterns and batches and countably many A still gives only countably many positive scales on this ray.

The exceptional input set is measurable for the needed Fubini argument. One may use the set of all arrays admitting the stated finite stationary equations with binary masks, sign conditions, exact within-class equality and a nonzero feature. It is the projection of a finite union of Borel sets in finite-dimensional Euclidean spaces and thus universally measurable. Alternatively, by imposing integer bounds on all coordinates and reciprocal lower bounds on each strict inequality in each fixed pattern, it is a countable union of compact projections. Applying polar integration proves the theorem. The last assertion follows by the same compactness and margin argument as in Theorem 1.

## Scope

The argument is for a joint density of all training inputs and fixed positive penalties. Sphere normalization fixes radii and is not automatically covered. Countability of the candidate set is crucial at two examples. At one example per class the within-class statement is vacuous. This proof supplies no practical lower bound on the size of the gap and does not imply that AdamW settles.
