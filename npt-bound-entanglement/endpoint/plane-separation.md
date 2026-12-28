# Separation tests for unrelated four-qutrit support planes

28 December 2026. These consequences of [the common-plane
theorem](tn-four-plane.md) apply to unrestricted rank-two inputs.
The third test concerns a putative negative global minimizer.
All tests are necessary for negativity in their stated settings.
They leave a region of possible negative values.

Let $C$ be a matrix on four qutrits with rank two and
$\|C\|_F=1$. Its range and co-range are $U,V$. Write
$M=(\mathrm{id}-\operatorname{Tr}(\cdot)I/2)^{\otimes4}$,
$q=\langle C,MC\rangle_F$, $T=I-M$.
A scalar local factor has M eigenvalue $-1/2$, a traceless one
has eigenvalue 1. Thus $-I/2\preceq M\preceq I$.
For any two-plane W and numbers $a\ge b\ge0$ with $a^2+b^2=1$ put
$$
 \gamma_W(a,b)=\frac{(a-b)^2+8ab^2 D_W/(a+b)}{16},
 \qquad B(x)=\frac{\sqrt{1+2x}+2\sqrt{1-x}}{3}.
$$
Here $D_W$ is the twelve-test mean on a unit purification of
$\Pi_W/2$. The common-plane theorem gives the lower bound
$\gamma_W(a,b)$ on every unit matrix of that singular spectrum
supported in W. One can always weaken this to $(a-b)^2/16$.

## 1. A test on every plane, without stationarity

Let $u\ge v$ be the two singular values of $\Pi_W C\Pi_W$.
If $q<0$, then for every W and every pair $a,b$ as above,
$$
                  au+bv < B(\gamma_W(a,b)).                       \tag{1}
$$
In particular a single reverse weak inequality proves $q\ge0$.
No relation between the support planes is assumed.

Indeed put $L=(I+2M)/3$, a positive contraction on the space of
matrices. For a unit X supported on W with singular values a,b,
set $x=\langle X,LX\rangle,\ y=\langle C,LC\rangle$.
Cauchy–Schwarz applied to L and $I-L$ gives
$$
 |\langle C,X\rangle|\le\sqrt{xy}+\sqrt{(1-x)(1-y)} .
$$
Since $y<1/3$ and $x\ge(1+2\gamma_W)/3$, the right side is
strictly below $B(\gamma_W)$. This follows by writing the two
square-root pairs as unit vectors in the first quadrant.
Aligning the two singular frames of X with those of the compression
attains $au+bv$.

## 2. A stronger test for stationary witnesses

Suppose $q=\lambda<0$ and C is stationary on the rank-two unit
sphere. Then for $W=U,V$,
$$
                    (au+bv)^2\le\frac{1-\gamma_W(a,b)}{1-\lambda}
                               < 1-\gamma_W(a,b).                 \tag{2}
$$
Indeed variations with range in U or co-range in V are tangent to
the rank-two manifold. Stationarity gives
$MC=\lambda C+R$ with $R=(I-\Pi_U)R(I-\Pi_V)$. Consequently
$\langle TC,X\rangle=(1-\lambda)\langle C,X\rangle$
for any X on U or V. Apply Cauchy–Schwarz to T and take the same
singular frames as above.

Dropping $D_W$, the explicit restrictions are
$$
 \begin{cases}
    15(u^2+v^2)-2uv<14, &v\ge u/15,\\
    16u^2<15, &v<u/15.
 \end{cases}                                                       \tag{3}
$$
For the first case maximize the quotient of
$16(au+bv)^2$ by $15(a^2+b^2)+2ab$. The maximizing pair
is proportional to $(15u-v,15v-u)$ unless both are zero.
For the second case the maximum is at b zero.

## 3. A midpoint test at any global negative minimum

Write $a,b$ for the singular values of C itself.
Let $\theta\in[0,\pi/2]$ be the largest principal angle between
U and V. Choose orthonormal principal frames $u_i,v_i$ with
$\langle u_i,v_j\rangle=\delta_{ij}\cos\theta_i$. Let W be the
plane with orthonormal frame $w_i=(u_i+v_i)/(2\cos(\theta_i/2))$.
Set $\epsilon=\sin^2(\theta/2)$ and
$c=\min\{1/\sqrt2,b(a+b)\}$.
A global negative minimum must obey
$$
       \boxed{\quad \epsilon >
          \frac{1-\sqrt{1-\gamma_W(a,b)}}{1+c} .\quad}             \tag{4}
$$
For a negative stationary point the same holds with $c=1/\sqrt2$.
For a general negative input without stationarity one still has
$\epsilon>1-B(\gamma_W(a,b))$.

To prove these assertions, put X on W with the same two-by-two
coefficient matrix in the w frames as C has in the u,v frames.
Writing out each matrix element with its two cosines gives
$$
 \langle C,X\rangle\ge 1-\epsilon,\qquad
 Z=(I-\Pi_U)X(I-\Pi_V),\quad
 \|Z\|_F\le\epsilon,\qquad \|Z\|_1\le\epsilon(a+b).
$$
The norm bounds follow by two contractions of operator norm at
most $\sin(\theta/2)$. The general-input statement follows from
Section 1. Under stationarity, $T^2\preceq(3/2)T$ gives
$$
 \|R\|_F^2=\|TC\|_F^2-(1-\lambda)^2
            \le(1-\lambda)(1/2+\lambda).
$$
Thus $|\langle R,X\rangle|/(1-\lambda)\le\epsilon/\sqrt2$.

At a global minimizer also
$\|R\|_{\mathrm{op}}\le (1-\lambda)b$.
Indeed every rank-two unit Y satisfies
$|\langle TC,Y\rangle|^2\le(1-\lambda)\langle Y,TY\rangle
 \le(1-\lambda)^2$.
The maximum on the left is the sum of the two largest squared
singular values of TC. Since $TC=(1-\lambda)C-R$ is block
diagonal between the two pairs of orthogonal subspaces, the claimed
operator norm bound follows. Pairing R with Z in operator and
trace norms now gives the alternative constant $b(a+b)$.
Finally
$$
     1-(1+c)\epsilon
       \le\frac{|\langle TC,X\rangle|}{1-\lambda}
       \le\sqrt{\frac{1-\gamma_W(a,b)}{1-\lambda}}
       <\sqrt{1-\gamma_W(a,b)} ,
$$
which is (4). This use of the normal component improves the small
angle comparison by making the loss quadratic in the angle.

As an example independent of the geometric term, a negative stationary
point (including a global minimizer) with singular ratio at most $3/4$ must satisfy
$\sin^2(\theta/2)>1/1400$. Indeed $(a-b)^2\ge1/25$
so $\gamma_W\ge1/400$, and $1+c<7/4$.
The inequality $1-\sqrt{1-\gamma}\ge\gamma/2$ gives the result.

## Checks

Run `python -B check_plane_separation.py` with NumPy and the accompanying
check_signed4.py. It checks the rational angle constant and 120
seeded comparisons of the midpoint, contraction and quotient formulas,
including coincident and orthogonal supports. The largest numerical
identity error was below $9\cdot10^{-16}$. No physical negative
test point is assumed or supplied.
