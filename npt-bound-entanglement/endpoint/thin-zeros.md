# Passing equality through a thin qutrit site

This note uses the notation $q_n,\mathcal B_J,E$ in [zeros-three.md](zeros-three.md). Write $\mathrm{EP}_m$ for nonnegativity on all matrices of rank at most two and $\mathrm{ZC}_m$ for the assertion that all nonzero zeros among those matrices have form (1) there. These are statements at $t=1/2$ on $m$ qutrits.

**Proposition.** Suppose $\mathrm{EP}_m$ and $\mathrm{ZC}_m$. At $m+1$ sites every thin rank-two matrix has nonnegative value. Every thin zero belongs to some $\mathcal B_L$. In particular this classifies all thin zeros at four sites by the three-copy results.

The nonnegativity step is the usual removal of a site with two-dimensional local support, as in [T. S. Tomar](https://hexagonmath.org/2611.00466v1). We give the details here to identify all the compressions that must vanish. Adjoint preserves the form and the stated zero classes. Indeed the inverse spin matrix is a signed transpose of itself, and $K E^{\otimes|J|}$ alternating implies $K^* E^{\otimes|J|}$ alternating on a qubit block, by congruence and conjugation. Any rank-two alternating matrix is an alternating dyad difference, as one sees by choosing a basis of its range.

By adjoint take the thin side to be the range. Use a common local basis so that the last row of blocks is zero on the distinguished qutrit. In vectorized order its restricted form is the identity on $\mathbb C^2\otimes\mathbb C^3$ minus the projection onto the vector $\Omega_2$. Here and below projection onto a vector means projection onto its line. On the matched two-dimensional column space this equals three times the Haar average of $|l\otimes\bar v\rangle\langle l\otimes\bar v|$ over orthonormal $l,v$ in the plane, by unitary invariance on traceless two-by-two matrices and trace. On the extra column line it is identity. Each compressed matrix $(l^*\otimes I)C(v\otimes I)$ has rank at most two, and so has nonnegative $q_m$. This proves nonnegativity. Equality requires vanishing for every orthonormal pair in that plane by continuity, and for every $l$ against the extra column line. For fixed $l$, the form on arbitrary column compressions is positive semidefinite by $\mathrm{EP}_m$, so its zeros form a linear subspace. Therefore
$$
         q_m((l^*\otimes I)C(v\otimes I))=0
         \quad\text{for all }l\in\mathbb C^2,\ v\in\mathbb C^3,\ l^*v=0.
                                                                    \tag{2}
$$

Write $C=A B^*$ with $A,B$ injective two-column maps and denote their distinguished-site rows by $A_0,A_1,0$ and $B_0,B_1,B_2$. For $t,s\in\mathbb C$ take $l=(1,\bar t,0)$ and $v=(-t,1,s)$. Equation (2) gives zeros
$$
           D(t,s)=A(t)B(t,s)^*,\quad
           A(t)=A_0+t A_1,\quad B(t,s)=-\bar t B_0+B_1+\bar s B_2.
$$
If $D$ vanishes identically, comparing coefficients gives zero off-diagonal blocks, zero extra column and $C_{00}=C_{11}$. Thus $C=\Pi_2\otimes R$ with $R$ rank one. Otherwise on the open set where $D\ne0$ its rank is two by the strict dyad bound, and all these operators have form (1) by $\mathrm{ZC}_m$.

There is a nonempty open ball in parameter space on which we may use one fixed nonempty active set $J$, with local dimension exactly two on each active site. Here is a justification of this choice. A common one-dimensional support on an active qubit means that $p,r$ in (1) both have the same linear factor there. The corresponding spin pair contributes a dyad and the site can be moved into $I$. Repeat until all active local dimensions are two. For any fixed $J$, the set of nonzero matrices of form (1) is relatively closed among rank-two matrices, by compactness after normalization. The wedge may be taken on orthonormal columns with a scalar absorbed into the spectator factor. First restrict to a ball on which the local ranks of the ranges at every site are constant, by using maximal nonzero minors of the polynomial flattenings of $A(t)$. The finite closed cover of that ball by sets $J$ having the required ranks gives one containing an open ball.

On this smaller ball $A(t)$ and $B(t,s)$, regarded as tensors with a two-dimensional label $Q$, each factor across $I\mid JQ$, since their column spaces are the range and co-range of (1). Moreover on every $j\in J$ their two-dimensional local supports agree, by the spin representation (1). The support of $A(t)$ is holomorphic in the parameters and that of $B(t,s)$ is antiholomorphic. Indeed choose a nonzero two-row minor of a two-column basis from each flattening and divide by its two-by-two coordinate matrix to write the plane in a common graph chart. The graph entries have both dependencies and consequently are constant on a smaller ball. Thus there is one fixed product of qubit planes on $J$. These plane inclusions and both rank-one flattening conditions extend by polynomial identities to all parameters.

Now every linear combination of $A_0,A_1$ is a product across $I\mid JQ$ or zero, by homogeneity. Likewise every linear combination of $B_0,B_1,B_2$ is a product or zero. In a linear subspace of such tensors either all first factors are parallel or all second factors are parallel. Indeed two nonparallel first factors force parallel second factors by taking a sum, and any third tensor can be compared with one of those two first factors.

If the $JQ$ factor of $A(t)$ is fixed up to scale, the same holds for $B(t,s)$, and conversely. To see this use the fixed qubit coordinates on $J$ and let $P,Q'$ be their full-rank active two-column maps on the ball. The matrix $P(Q')^* E^{\otimes|J|}$ is alternating. Its range is that of $P$, so it is a scalar multiple of $P E P^T$. Multiplication by a left inverse of $P$ shows
$$
                      (Q')^* E^{\otimes|J|}\ \propto\ E P^T.
$$
This is an invertible relation on the two maps up to scalar. A fixed-factor condition on the ball again extends to all parameters. Consequently $C$ is the same active spin wedge times a dyad on $I$ together with the distinguished site. This is the desired form.

In the remaining case both $I$ factors are fixed up to scale. Then $C$ is a dyad on $I$ times an operator on the other sites whose range lies in a product of qubit planes, including the distinguished site. The dyad has strictly positive value, so that operator has value zero. Apply the polynomial argument in Section 4 of [zeros-three.md](zeros-three.md). This finishes the proof.

## Consequence for four copies with one factored vector

If the range or co-range of a rank-two matrix on four qutrits contains one nonzero vector factoring across a site and its complement, [one-site.md](one-site.md) proves $q_4\ge0$. In fact **every zero in this class belongs to some $\mathcal B_J$**.

Take the range case, so $C=(|0\rangle\otimes u)v^*+yz^*$. In the notation of Sections 1–3 there, equality forces $B=0$, and at least one of the lists $y_1,y_2$ or $z_1,z_2$ to be dependent by the strict part of the two-column lemma. Here $B$ is the sum of the four off-square slice values in that note. If $y_1,y_2$ are dependent, the range is thin at this site. Otherwise $C_{i0}=y_i z_0^*$ has value zero for $i=1,2$. Strict dyad positivity gives $z_0=0$. Dependence of $z_1,z_2$ lets us rotate the complementary plane so that $z_2=0$, preserving $B=0$. Then $C_{02}=u v_2^*$ also has value zero, whence $v_2=0$. The co-range is thin. In both cases apply the proposition.
