# A four-copy qutrit Werner bound from the equations at a negative minimum

28 December 2026. Computer-assisted estimate for arbitrary complex input.
The check uses exact small representation algebras, Gram factors and
explicit error bounds for binary64 operations. The interval extension
also uses the integer certificate in [graded-four.md](graded-four.md).

## Result

Use the Werner numerator $I+\alpha F$ on two qutrits, where $F$
interchanges the two systems, and put $t=-\alpha$. For a matrix $C$
on $(\mathbb C^3)^{\otimes 4}$ put
$$
 p=\|C\|_F^2,\qquad q_t(C)=\sum_{J\subseteq[4]}(-t)^{|J|}
                            \|\operatorname{Tr}_J C\|_F^2 .
$$
For every **nonzero complex matrix of rank at most two** the bounds are
$$
 \boxed{\quad q_{1/2}(C)>-0.00000152\,p,\qquad
                  q_{0.4999939}(C)>5\cdot10^{-9}p .\quad}       \tag{1}
$$
Thus the qutrit Werner state is undistillable from four copies for
$$
                  -0.4999939\le \alpha\le 1 .
$$
Here the rank is across the two parties, after grouping the four copies.
The number five below counts auxiliary replicas of the two factors of
a rank-two matrix. The proof places no restriction on their support
planes. It leaves open nonnegativity at $t=1/2$, and gives no
all-copy conclusion there. A one-site rank-two projector times three
rank-one projectors gives zero at that endpoint.

For comparison, [Tomar, Theorem 1.4](https://hexagonmath.org/pdf/2611.00464v1#page=2)
gives the qutrit four-copy bound through $t=0.4979$. The proof of
the first estimate in (1) is independent of that certificate and of
the earlier preliminary estimates in this project. The
[Mishra–Senthilkumar results on Hermitian inputs](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/four-replica-notes/FOUR_COPY_THEOREMS.md)
have a different scope.
No claim of priority is intended.

## A hypothetical negative minimum

Write $C=AB^*$, with $A,B$ having two columns. Regard them as
vectors $a,b$ in $K=(\mathbb C^3)^{\otimes4}\otimes\mathbb C^2$
by appending the column index as a qubit $Q$. Let $d=162$ and
$s=\sqrt d$. Between two replicas let $F_i$ and $Q_0$ swap
physical site $i$ and the qubit, respectively. Define
$$
         W=Q_0\prod_{i=1}^4(I-F_i/2).
$$
Contracting the shared column indices and the sites in $J$ gives
$\langle ab,Q_0\prod_{i\in J} F_i\,ab\rangle=\|\operatorname{Tr}_J AB^*\|_F^2$.
Consequently the expectations of $W,Q_0$ are $q_{1/2},p$.

The minimum of $q_{1/2}/(2p)$ exists by compactness at fixed norm.
Suppose it equals $-\mu<0$. Choose $A$ equal to an isometry onto
a two-plane containing the range, divided by $\sqrt2$. Rescale $C$
to $p=1/2$ and take $B=2C^*A$. Both vectors have norm one and
$a$ has qubit marginal $I/2$. This construction also covers rank one.
On **all** product vectors the form for $W+2\mu Q_0$ is nonnegative
by the definition of the minimum, including when the matrix product
is zero. At the chosen pair it vanishes. Fixing either vector gives a
positive semidefinite operator annihilating the other vector.

For $r=4,5$ write $X_r=P_a^{\otimes(r-1)}\otimes P_b$ with
$P_u=uu^*$. In $r$ slots let $W,Q_0$ act on the last two, and
let $S$ interchange those complete slots. Write $C_a X$ for
$\operatorname{Tr}_r(SXS)/s$ and $C_b X=\operatorname{Tr}_r(X)/s$.
Use the **right product** convention
$$
 D_a(M)X=C_a(XM),\qquad D_b(M)X=C_b(XM).
$$
Let $R_a X$ trace only the physical systems of the final slot of
$SXS$, divided by 9, leaving the extra qubit last. Set
$G X=R_a X-(\operatorname{Tr}_{Q_r}R_a X)\otimes I_2/2$.
Use the appropriate slot count on each map, with adjoints taken in
the real Hilbert–Schmidt pairing $\mathrm{Re}\operatorname{Tr}(H^*X)$.
A Hermitian part can always be taken on an input tested on a projector.

The two annihilations, using $C_a(X_r Q_0)=C_a X_r/2$, give
$$
 \begin{split}
 G X_r&=0,\qquad \langle W,X_r\rangle=-\mu,\\
 D_a(W) X_r&=-\mu C_a X_r,\qquad
 D_b(W) X_r=-2\mu D_b(Q_0) X_r .                            \tag{2}
 \end{split}
$$
In particular $C_a X_5=X_4/s$. Every partial transpose of
$X_r$ on any subset of whole replicas remains positive. No
assertion of positivity under a transpose of only one site of a
replica is needed.

## What the certificate tests

The replay uses only real matrix data. Denote the positive scale
in the archive by $b_0$. For a cut let $P_i$ first permute slots,
then transpose the indicated whole slots. Use the following orders.
Capital letters denote transposed slots. Equal a's retain their
relative order within each group.

| $i$ | Four slots | Five slots |
|---|---|---|
| 0 | aaab | unused |
| 1 | aaaB | aaaaB |
| 2 | aabA | aaabA |
| 3 | aaBA | aaaBA |
| 4 | unused | aabAA |

All $L_i,D_i,V_i$ below are **negative semidefinite**, defined by
negative Gram matrices in these charts. Use $L_i,D_i$ on the four
short cuts, and $V_i$ on the four long cuts. Put $c=0.002096256$.
The stored gauge multipliers are $F_5,F_4,F_{\rm wide}$.
The unrestricted multipliers $g,h$ act on four slots and $j,k$
on three. Write Hermitian parts implicitly and set
$$
\begin{split}
 L &= G^* F_4 + D_a(W)^*j + D_b(W)^*k+\sum_i P_i^*L_i ,\\
 V &= C_a^*j+2D_b(Q_0)^*k,\qquad
 N=V+\eta W+\sum_i P_i^*(D_i-L_i)/c ,\\
 B_5&=W+b_0\left(G^* F_5-D_a(W)^*g+D_b(W)^*h+
                   C_a^*L+\sum_i P_i^*V_i\right),\\
 H&=-2b_0 D_b(Q_0)^*h,\\
 A_{\rm wide}&=(b_0/s)(g-V) + G^*F_{\rm wide}-\eta_{\rm wide}W,\\
 A_{\rm small}&=(b_0/s)(g-N).
\end{split}                                                       \tag{3}
$$
The two $\eta$'s are nonnegative. The following inequalities are
checked after restriction to the symmetric first $r-1$ slots, with
the final slot free. Both qubits and physical coordinates are included
in every complete slot.
$$
 \begin{array}{c|cc}
 r=5 & B_5\succeq-0.000000692\,I & H\preceq0.051\,I\\
 r=4 & A_{\rm wide}\preceq0.79\,I & A_{\rm small}\preceq0.036\,I .
 \end{array}                                                     \tag{4}
$$
See [replay-five.md](replay-five.md) for the matrix conventions,
the error analysis and the repeatable verification. Equation (4)
is the only expensive step in the endpoint estimate.

## Eliminating the unknown multiplier

Write $X=X_5,\ Y=X_4,\ z=0.000000692$. First, (2) and the signs
of the four $L_i$ imply $\langle L+\mu V,Y\rangle\le0$. Therefore
$$
 -z\le\langle B_5,X\rangle
 \le-\mu+\mu\left(\langle H,X\rangle
                    +(b_0/s)\langle g-V,Y\rangle\right)
 \le-\mu(1-0.051-0.79).
$$
For the last inequality $G Y=0$ and $\langle W,Y\rangle=-\mu$
allow the wide test. This proves $\mu\le z/0.159<c$ without
an input bound on the minimum.

Now $L_i+\mu(D_i-L_i)/c$ is a convex combination of two negative
matrices. Also $\mu\eta\langle W,Y\rangle\le0$. Thus
$\langle L+\mu N,Y\rangle\le0$. Repeating the argument with
$N$ and the small test gives
$$
             2\mu\le \frac{2z}{1-0.051-0.036}
                  =\frac{173}{114125000}<0.00000152 .
$$
This proves the first part of (1) in the only case that needed a bound.
All decimal constants in (1)–(4) stand for exact rationals.

## From the estimate to undistillability

The [graded inequalities](graded-four.md) imply
$$
 q_t(C)\ge (1-t)^3(1-2t)p+16t^4q_{1/2}(C),\qquad 0\le t\le1/2 .
$$
Indeed the degree $j\le3$ sums of products of $2I-|\Omega\rangle
\langle\Omega|$ on $j$ sites and identities elsewhere are at least
$\binom{3}{j}p$, where $\Omega=\sum_i |ii\rangle$.
Expand each factor as $(1-2t)I+t(2I-|\Omega\rangle\langle\Omega|)$.
The lower bound divided by $p$ after substitution decreases with t.
At $0.4999939$ it exceeds $5.12\cdot10^{-9}$ by rational arithmetic.
For $t\le0$ each factor is positive. This proves the interval using
the Schmidt-rank-two distillability criterion.

## Reproduction

Use a 64-bit Python environment with NumPy, SciPy and python-flint.
Run from the extracted verification directory with one BLAS thread.

    python -B verify_graded.py
    python -B verify_lift5.py

The first check verifies the three integer inequalities. The second
checks all sixteen multiplier and frame files by hash, verifies (4),
then evaluates the rational numerical implications. The inputs needed
for these checks are in five-certificate alongside the scripts. No solver or private
optimization cache is needed. Keep assertions enabled.
