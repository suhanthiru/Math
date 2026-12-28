# A constrained spectral test for the full Werner minimum

28 December 2026. This reduction applies to every copy count,
including the unrestricted complex four-qutrit problem. It preserves
the value of the minimum. It does not settle its sign.

Let $H=(\mathbb C^3)^{\otimes n}$, $D=\dim H$,
$P=\prod_{i=1}^n(I-tF_i)$, $0\le t\le1/2$, and
$$
       q(C)=\sum_J(-t)^{|J|}\|\operatorname{Tr}_J C\|_F^2 .
$$
Each $F_i$ swaps the ith sites between the two H factors.
The starting crossed inequality is in
[Mishra and Senthilkumar, Corollary 6](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L244-L263).
We allow a prescribed constraint on the crossed pair, including
one that depends nonlinearly on both members.

## 1. The reduction

Let $f$ be any continuous complex function on pairs of unit
vectors satisfying, for some nonzero integer k and all phases u,
$$
                  f(ua,\bar u b)=u^k f(a,b).                       \tag{1}
$$
Only **one** such equation will be imposed. Examples are

* $b^*a=0$, more generally $b^*Ha=0$ for any fixed matrix H,
* $\det(\operatorname{Tr}_{i^c}ab^*)=0$ at a prescribed site i,
* $\langle aa,Pbb\rangle=0$, where juxtaposition denotes tensor
  product,
* the vanishing of any positive-degree homogeneous polynomial in
  the entries of $ab^*$.

In the first example H denotes a matrix rather than the space.
For unit a,b, set
$$
 L_b=(I\otimes b^*)P(I\otimes b),\qquad
 T_{ij}=\langle ij,Pab\rangle,\qquad
 G_{ab}=\begin{pmatrix}L_b&-T\\-T^*&\overline{L_a}\end{pmatrix}.
$$
For a subspace E use $G|_E$ for its Hermitian compression.

**Theorem.** With the constraint given by (1),
$$
 \boxed{\quad
 \min_{\operatorname{rank} C\le2,\ \|C\|_F=1}q(C)
     =\min_{\|a\|=\|b\|=1,\ f(a,b)=0}
            \lambda_{\min}(G_{ab}|_{a^\perp\oplus H}) .\quad}       \tag{2}
$$
In particular a search restricted to an orthonormal pair can recover
the exact unrestricted minimum by a matrix of order $2D-1$.
At four qutrits that order is 161. The pair still ranges over a
continuous space.

For $C=ad^*-cb^*$ one has
$$
             q(C)=(c,\bar d)^*G_{ab}(c,\bar d).                    \tag{3}
$$
Indeed the rank-one forms are $c^*L_b c,d^*L_a d$, and the
cross term uses $\langle ab,Pcd\rangle$. Adding
$(\gamma a,\bar\gamma b)$ to $(c,d)$ preserves C, and
$G_{ab}(a,\bar b)=0$. Thus one can remove the redundant direction
by choosing $a^*c=0$. Now $\|C\|_F^2=\|c\|^2+\|d\|^2$.

Conversely let $C=XY^*$ have rank two, with both factors of
full column rank. On the unit sphere in $\mathbb C^2$ put
$$
 v=(-\bar z_2,\bar z_1),\qquad
 a=Xz/r,\quad b=Yv/s,\quad
 r=\|Xz\|,\ s=\|Yv\|,\quad c=-sXv,\quad d=rYz .
$$
Then $zz^*+vv^*=I$, so every such z gives the required C. The
function $z\mapsto f(a,b)$ on the three-sphere transforms by
$u^k$ on each phase circle. It must have a zero. Otherwise its
normalization to modulus one has winding number k on that circle,
whereas the circle bounds a disk in the three-sphere. For instance
contract $u z$ to a fixed perpendicular unit w through the
vectors $\cos(\theta)u z+\sin(\theta)w$. This proves (2) on the
rank-two locus by shifting c,d as above. Unit rank-one matrices
are limits of unit rank-two ones. Compactness of the constrained
pairs and unit responses shows that the minimum is attained.
For a homogeneous polynomial the simpler argument is to substitute
the unnormalized $Xz(Yv)^*$. Its entries are holomorphic quadratics
in z, so a nonconstant binary form vanishes at a projective point.
This parametrizes a conic.

In particular, if a rank-two C is negative, **every** crossed pair
on its conic gives a negative eigenvalue. A negative response at any
one pair conversely gives a rank-at-most-two witness by (3). If C
attains the global minimum, all its pairs attain the same compressed
least eigenvalue, whether or not the pairs satisfy the chosen constraint.

## 2. Removing the known singular pair

Factor $L_b=R^*R$, $\overline{L_a}=S^*S$, possible since
$P\succeq(1-t)^n I$. Put
$$
       N=R^{-*}T S^{-1},\qquad u=Ra,\quad v=S\bar b,\quad
       h=\langle ab,Pab\rangle=\|u\|^2=\|v\|^2 .
$$
Then $Nv=u,\ N^*u=v$, from the kernel in (3). The exact sign
criterion for the whole rank-two problem is
$$
             \|N-uv^*/h\|_{\rm op}\le1
          \quad\text{on all pairs satisfying (1) and }f=0.         \tag{4}
$$
Indeed congruence of G gives diagonal identities and off-diagonal
blocks $-N,-N^*$. Removing the displayed singular pair of value
one preserves the contraction test. The deleted value need not be
the largest if a negative example exists. The same criterion tests
the lower bound $q(C)\ge\eta\|C\|_F^2$ by replacing P everywhere
in the response with $P-\eta I$ for $\eta<(1-t)^n$.
At an attained rank-two minimum $\eta$ in this range, the norm
in (4) for the shifted operator is exactly one all along its conic.
Indeed the shifted G is PSD and (3) supplies a second null vector
independent of the redundant direction.

An equivalent formulation has no inverses. For $x,y\perp a,b$
respectively, write $U=(a x-x a)/\sqrt2$ and $V=(b y-y b)/\sqrt2$.
Use $P^{[2]}$ for two independent copies of P, reordering both
row factors before both column factors. Then (4) is equivalent to
$$
 |\langle U V,P^{[2]}(aa)(bb)\rangle|^2
  \le \langle U(bb),P^{[2]}U(bb)\rangle
      \langle (aa)V,P^{[2]}(aa)V\rangle .                          \tag{5}
$$
In fact the first amplitude is
$h\langle xy,Pab\rangle-
\langle xb,Pab\rangle\langle ay,Pab\rangle$.
The two right factors are
$h\langle xb,Pxb\rangle-|\langle xb,Pab\rangle|^2$ and its
counterpart with ay. These are exactly the scalar contraction
test between $Rx$ and $S\bar y$ after projecting off u,v
and multiplying each form by h. It suffices to test perpendicular
x,y since adding a multiple of a or b leaves the wedges unchanged.

## 3. Reproduction

Run `python -B anchor_conic.py` with NumPy and SciPy. It uses explicit
site swaps for G, independent partial traces for q, and tests
zero or negative shifts. The 66 seeded constructions cover
n from 1 through 4, the trace condition, one prescribed entry and
for n above one a one-site determinant. The maximum absolute error
in anchor_conic.log was below $1.4\,10^{-15}$. Four separate
product controls give deflated norm one. These are numerical
checks of the reduction and do not sample all pairs.

The final error column compares (5) to the scalar expressions by
summing the two terms of each exterior vector on the two copies
independently. In addition, subtracting $0.01I$ from P gives a
deliberately failing control at each of the four product pairs.
The compressed response has value $-0.01$, and the deflated norm
ranges from 1.0204 to 1.1905. The shift concerns the test only.
