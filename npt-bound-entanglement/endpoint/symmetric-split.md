# A symmetric range reduces exactly to the bosonic Werner problem

28 December 2026. This all-copy reduction is analytic. It extends the
scope of any bosonic-sector result, without requiring permutation
symmetry of the other plane. It does not yet settle the unrestricted
endpoint.

Let $H=\mathbb C^3$, $S_m=\operatorname{Sym}^m H$ and let
$\Pi_m$ be its orthogonal projector. Write
$B=I-\tfrac12|\Omega\rangle\langle\Omega|$,
$\Omega=\sum_{j=0}^2|jj\rangle$. With
$\operatorname{vec}(uv^*)=u\otimes\bar v$,
$q_n(C)=\langle\operatorname{vec}C,B^{\otimes n}\operatorname{vec}C\rangle$
using paired sites.

## Conclusion

For every n and **every rank**, if $\Pi_n C=C$, then
$$
 q_n(C)=q_n(C\Pi_n)+q_n(C(I-\Pi_n))\ \ge\ q_n(C\Pi_n).            \tag{1}
$$
At rank at most two equality in this inequality requires $C=C\Pi_n$.
The same assertions apply with the two sides exchanged.
In particular the endpoint on rank-two operators on $S_n$ is
equivalent to the endpoint with only the range in $S_n$. Every
zero of the latter is fully bosonic if the bosonic inequality holds.

[Mishra and Senthilkumar, bosonic-sector notes, §§1–4](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/bosonic-sector-notes/NOTES.md)
give the spectrum when both sides are symmetric, including the
alternating signs proved there by a beta integral. Here a *rectangular*
version with different numbers of symmetric factors is combined with
a factorization on a pair of alternating output sites. We do not use
a positivity assumption for any lower copy count.

## A rectangular operator

For $m\ge k\ge0$ let $R_{m,k}$ act on $S_m\otimes H^{\otimes k}$.
Compress B on each of the first k matched pairs with identity on the
remaining $m-k$ sites of the first party. The matrix entries between
coherent vectors on the first party are operators on the second,
$$
 (\langle u^{\otimes m}|\otimes I)R_{m,k}(|v^{\otimes m}\rangle\otimes I)
       =s^{m-k}G^{\otimes k},\qquad
 s=u^*v,\qquad G=sI-\tfrac12\bar u v^T.                            \tag{2}
$$
These entries determine the operator because pure powers span $S_m$.
In particular $R_{m,k}$ commutes with every permutation on the
second party. We prove the following facts.

* If $m>k$, $R_{m,k}$ is positive semidefinite. Every nonzero
  vector of Schmidt rank at most two has strictly positive expectation.
  For $m\ge k+2$ it is positive definite.
* If $m=k$, the compression to $S_m\otimes S_k^\perp$ is positive
  semidefinite, with strictly positive expectation at every nonzero
  vector of Schmidt rank at most two in this subspace.

At $m=k=n$ the second assertion and commutation prove (1).
The projections are local with respect to the two parties, so removing
one summand does not increase the rank. The real permutation projector
acts identically on the conjugate copy.

## Both sides symmetric

On $S_m\otimes S_k$ use the usual normalized occupation bases and
annihilators $a_i,b_i$. Set $A=\sum_{i=0}^2 a_i b_i$. Direct
expansion gives
$$
 R_{m,k}\big|_{S_m\otimes S_k}
    =\sum_{j=0}^k\frac{(-1/2)^j (m-j)!}{j!m!}\,(A^*)^j A^j.       \tag{3}
$$
In fact the partial inner product against $\Omega$ on a matched
pair of symmetric tensors is $A/\sqrt{mk}$. This holds on pure
powers and then by linearity. For j specified pairs iterate, multiply
by the adjoint and count the $\binom{k}{j}$ choices.

Each degree space splits into $\ker A$ and $\operatorname{im} A^*$.
Iterate on the source of $A^*$. On the bidegree $(m,k)$ one has
$[A,A^*]=(m+k+3)I$, where the maps connect consecutive bidegrees.
Consequently on $(A^*)^r\ker A$ starting in bidegree
$(m-r,k-r)$, the eigenvalue of $A^*A$ is $r(m+k+2-r)$.
The subspaces are orthogonal since these eigenvalues are distinct.
Iterating gives the eigenvalues of (3) as
$$
 \begin{aligned}
 \gamma_r
 &=\sum_{j=0}^r (-1/2)^j \binom rj
               \frac{\binom{m+k+2-r}j}{\binom mj}\\
 &=\frac{\int_0^1(t-1/2)^r t^{m-r}(1-t)^{k+1-r}\,dt}
             {\int_0^1 t^m(1-t)^{k+1-r}\,dt},\qquad 0\le r\le k .
 \end{aligned}                                                    \tag{4}
$$
Expand $(1-1/(2t))^r$ against the denominator measure for the
second equality. The even values are strictly positive. For odd r,
pair t with $1-t$ on the two halves of the interval. The sign is
that of $m-k-1$, allowing zero. This proves positive definiteness
on this sector for $m\ge k+2$.

When $m=k+1$, the kernel is contained in $\operatorname{im}A^*$,
since $\gamma_0=1$. In the polynomial model, with the standard
factorial weights on monomials, $A^*$ is multiplication by
$z\cdot w=\sum_i z_i w_i$. A nonzero polynomial divisible by
$z\cdot w$ cannot have separated rank at most two. For rank one,
the bilinear factor is irreducible and involves both sets of variables.
At rank two write the polynomial $p_1(z)q_1(w)+p_2(z)q_2(w)$ with
both pairs independent. For generic $w,w'$, set $z=w\times w'$
using the complex bilinear cross product. The pair
$(p_1(z),p_2(z))$ is nonzero generically because the cross product
map is onto. Both evaluations at $(z,w),(z,w')$ vanish. Thus
$q_1(w)q_2(w')-q_2(w)q_1(w')=0$ generically and hence identically,
contradicting independence. Changes of monomial weights are invertible
on each party and preserve separated rank. This proves strictness at
Schmidt rank at most two on the symmetric sector.

## Removing one alternating pair

Use the isometry $J:H\to\wedge^2 H$ with
$Je_i=(e_j\otimes e_l-e_l\otimes e_j)/\sqrt2$ for cyclic $i,j,l$.
Then
$$
   J^*(G\otimes G)J=(\det G)G^{-T}
                 =\tfrac12 s(sI+v\bar u^T).                      \tag{5}
$$
The inverse notation is for invertible G. The identity extends by
the cofactor formula. The last equality follows from
$\det G=s^3/2$ and the rank-one inverse formula, or directly by
taking minors. The kernel $(sI+v\bar u^T)/2$ is the matrix entry
between u and v of the symmetric projector $P_+=(I+F)/2$ on
$H\otimes H$, where F is the swap.

Fix a pair on the second side. On its alternating subspace use J
to replace the pair by one qutrit. Equations (2) and (5) identify
the restricted $R_{m,k}$ as the compression of
$$
                        P_+\otimes R_{m-1,k-2}                    \tag{6}
$$
by the first-party inclusion $S_m\subset H\otimes S_{m-1}$.
Indeed the power of s from $R_{m-1,k-2}$ is $m-k+1$.
The distinguished second-party qutrit belongs to $P_+$.
The surplus of first-party factors in the rectangular operator
increases by one.

Induct on k, starting with $k=0,1$ where the whole second space
is symmetric. Formula (6) is positive semidefinite by the induction
hypothesis. If a rank-at-most-two vector has zero expectation in
(6), contract the two systems of $P_+$ against $u\otimes u$ for
any u. The remaining vector belongs to the kernel of $R_{m-1,k-2}$,
because (6) is positive semidefinite and $P_+(u\otimes u)=u\otimes u$.
The contraction is local on each party and preserves the rank bound.
By induction the remaining vector must vanish. When $m>k$ the
smaller operator is positive definite and no rank bound is needed
in this step.

As the squares $u\otimes u$ span the symmetric tensors, vanishing
of all contractions means the initial vector is alternating between
the distinguished first-party qutrit and the new second-party qutrit.
It is symmetric in all m first-party qutrits. For $m\ge k\ge2$
this is impossible for a nonzero vector. Conjugating by a swap of two
first-party sites gives the minus sign for the other site against the
distinguished second-party site as well. The product of three such
transpositions is the swap of the two first-party sites and would
give a minus sign there.

Finally each alternating-pair projection commutes with $R_{m,k}$
by (2). If an eigenvector on $S_m\otimes S_k^\perp$ had a negative
eigenvalue, its projection to some alternating pair would be nonzero
and retain the negative eigenvalue, contradicting (6). Here the
common kernel of all alternating-pair projections is exactly the
symmetric space. Likewise a vector of zero expectation on the
now positive semidefinite complement is a kernel vector. Its pair
projections preserve Schmidt rank, so strictness there follows from
the preceding argument. For $m>k$ the complement is positive
definite, as also needed in the induction. Together with (4), this
proves both claims.

## Reproduction

Run with Python and NumPy, with assertions enabled.

    python -B check_symmetric_split.py

The checks compare the two rational formulas in (4) on 2024
indices, verify 200 complex instances of (5), and compare direct
matrix compressions for all $1\le k\le m\le4$ with the spectrum
and splitting. For example, $R_{4,4}$ has dimension 1215. Its
symmetric block has minimum $-1/8$, and its complementary block
is positive semidefinite with nullity 105. Those kernel vectors
have Schmidt rank at least three by the proof above.
