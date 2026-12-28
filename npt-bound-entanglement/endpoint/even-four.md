# A four-qutrit bound with a penalty on exactly two scalar factors

28 December 2026. Computer-assisted theorem for every complex matrix
$C$ of rank at most two on $H=(\mathbb C^3)^{\otimes4}$.

## Statement

Use $p=\|C\|_F^2,\ S_i=\sum_{|J|=i}\|\operatorname{Tr}_J C\|_F^2$,
and $q_t=\sum_i(-t)^i S_i,\ q=q_{1/2}$. The local scalar projector
is $X\mapsto\operatorname{Tr}(X)I/3$. Let $P_j$ be the squared
Frobenius norm of the part of $C$ with exactly $j$ scalar factors
and the rest traceless. Thus
$$
 \sum_j z^jP_j=\sum_i ((z-1)/3)^i S_i,\qquad
 P_2=(S_2-S_3)/9+2S_4/27.
$$
Choose two-planes $V,W$ containing the ranges of $C,C^*$,
respectively. With $\Pi_V$ the orthogonal projection set
$$
 D(V)=\sum_{i=1}^4\det\operatorname{Tr}_{\widehat i}(\Pi_V/2),
 \qquad D=\max(D(V),D(W)).
$$
The trace in this display retains site $i$.

**Theorem.** For all such matrices and choices of planes,
$$
 \boxed{q+\tfrac12 P_2-\tfrac1{32}pD
       \ \ge\ \frac{2p-3P_1}{75000}\ \ge\ 0.}                      \tag{1}
$$
Equality in either inequality is equivalent to equality in both.
In particular $16P_2\le pD$ implies the Werner endpoint inequality,
with strict positivity unless $P_1=2p/3$. This works at $P_2=0$
with arbitrary $P_3,P_4$. A negative would have to satisfy
$16P_2>pD+32(2p-3P_1)/75000$.

For $C_R=\operatorname{Tr}_{R^c} C$, the condition $P_2=0$
is equivalent to all six identities
$$
 C_{\{i,j\}}=C_{\{i\}}\otimes I/3+I/3\otimes C_{\{j\}}
                         -(\operatorname{Tr} C)\,I\otimes I/9 .
$$
Indeed subtracting the right side extracts each pair's traceless
tensor traceless part. Its squared norm contributes one ninth of
that amount to $P_2$. These identities allow nonzero pair traces.

## Exact proof of (1)

We give the target and the comparison below. The accompanying
[single-four.md](single-four.md), §§2–3, specifies the frame,
permutation representation, tests and integer verification in detail.
This uses four-replica moments as in
[Tomar](https://hexagonmath.org/2611.00464v1).

Normalize $p=1/2$, the zero case being immediate. Write $C=AB^*$
where $A$ is a scaled frame with $AA^*=\Pi_V/2$ and $B=2C^*A$.
Both frames have unit Frobenius norm. In the averaged projector of
$\mathrm{vec}(A)^{\otimes3}\otimes\mathrm{vec}(B)$, a swap of one
A with B on the column qubit and $i$ physical sites evaluates
$S_i/\binom4i$. The unnormalized alternator on the three A slots at
one physical site evaluates $\mathcal A=6D(V)/4$. Put
$$
 E_V=q+P_2/2-pD(V)/32,\qquad L=2p-3P_1.
$$
The three integer targets in the coordinates
$(S_0,S_1,S_2,S_3,S_4,\mathcal A)$ are

| file | target | coefficients |
|:--|:--|:--|
| even4.npz | $864 E_V$ | $864,-432,264,-156,86,-9$ |
| single4.npz | $27L$ | $54,-27,18,-9,4,0$ |
| single_strong.npz | $432(q+L/2-pD(V)/16)$ | $864,-432,252,-126,59,-9$ |

For each target, the exact identity expresses it as a linear
combination of vanishing isometry equations plus
$\sum_h\operatorname{Tr}(Y_h X_h)$. Each $X_h$ is a compression
of a reordered partial transpose of the averaged product of replica
projectors and is positive semidefinite. Each rational $Y_h$ is
positive definite. The integer verifiers check the identities on all
6,892 spanning orbit sums. This stage proves $E_V,L\ge0$.

The compression matrices are identical in the three replays.
Writing $Y^E,Y^L$ for the first two families in the table, the
integer comparison verifies for all 600 blocks
$$
                   75000Y_h^E-32Y_h^L\succ0 .
$$
After taking traces this gives $75000 E_V\ge L$, since
$32\cdot 27=864$. Scaling back and applying the same argument to
$C^*$ proves (1). The subtracted test here is justified by positive
definiteness of the matrix differences.

If the first inequality is tight, choose the side attaining $D$.
Every positive compression has zero pairing with a positive definite
matrix, so all of them vanish. This implies $L=0$. Conversely,
$L=0$ forces the same vanishing and hence $E_V=E_W=0$. The
equality classification in [single-four.md](single-four.md), §4,
applies. For nonzero $C$ one has $D=q=P_2=P_3=P_4=0$, and the
matrix is an embedded qubit spin wedge with zero double traces times
a spectator dyad whose two local supports are orthogonal at every
spectator site. This classifies equality in (1). Other zeros of $q$
can have $P_2>0$.

## An example outside the double-trace-free class

For real $L_0\ge1$ write words for basis kets and take
$$
\begin{aligned}
 x_0&=L_0[0000]+[1012]+[1120]+[1201],& x_1&=L_0[1000]+[2211],\\
 y_0&=L_0[0222]+[2012]+[2120]+[2201],& y_1&=L_0[1222]+[0101].
\end{aligned}
$$
Set $C=x_0y_0^*+x_1y_1^*$ and $r=L_0^2$. The two planes are
orthogonal. Each uses all three levels at every site, since distinct
words in any one ket differ in at least two positions and the
one-site marginals of the plane projections are diagonal. For every
nonzero combination within either plane and every cut there is a
nonzero two-by-two minor. For a ket with nonzero coefficient choose
two of its words differing on both sides of the cut, with at least
one crossed word absent from the entire plane. The example checker
verifies all 28 such existence tests.

Grouping dyads with matching letters on the traced sites gives
$$
 (S_0,S_1,S_2,S_3,S_4)=(2r^2+8r+10,4r^2+8r+10,9,9,0).
$$
Consequently $(P_2,P_3,P_4)=(0,1/3,0)$ and $q=4r+49/8$,
so $q/p\to0$. At $r=1$ the earlier bound
$pD/32-9P_3/16$ is negative since $D=27/256$. Here (1) gives a
strictly positive lower bound.

## The unrestricted interval

For $\rho_\alpha=(I+\alpha F)/(9+3\alpha)$, the resulting
four-copy undistillability interval is
$$
                  \boxed{-0.497912482978\le\alpha\le1.}            \tag{2}
$$
At the endpoint $t=-\alpha=1/2$, if $p>0$,
$$
       q>-0.004115116\,p+0.006874\,P_4+0.00058\,pD .               \tag{3}
$$
Thus a putative negative minimum of $q/(2p)$ has magnitude less
than $0.002057558$. This leaves the unrestricted endpoint open.

Here is the scalar calculation. Let $c(t)_j=(1-3t)^j$ and
$a=(c(s)-\gamma c(r)-u{\bf1})/(1-\gamma-u)$ as defined in
[sector-extension.md](sector-extension.md), with $s=0.4979$,
$r=0.4978$, $\gamma=100000/7866333$ and $u$ from the
[earlier signed replay](../combined.json). Set
$$
 b=(2,-1,5/4,7/8,17/16),\quad
 d=c(1/2)+e_2/2-(2,-1,2,2,2)/75000 .
$$
Then $a\cdot P\ge0,\ b\cdot P\ge pD/16,\ d\cdot P\ge pD/32$.
The first uses the signed SDP comparison, the second the strong
certificate in the table and the third (1). Match coordinates
0 through 3 in
$$
            c(t)=A a+B b+C' d+g{\bf1}+h e_4.
$$
All four coefficients $A,B,C',h$ are positive at the two test
values. Thus $q_t\ge gp+(B/16+C'/32)pD+hP_4$. The following
strict lower bounds are checked using fractions.

| $t$ | $g$ | $B/16+C'/32$ | $h$ |
|:--|--:|--:|--:|
| 0.497912482978 | $1.3\cdot10^{-12}$ | 0.000003086 | 0.0000361 |
| 1/2 | −0.004115116 | 0.00058 | 0.006874 |

To extend to smaller nonnegative $t$, expand each factor as a convex
combination with identity. All lower copy counts at the tested $t$
follow by adjoining off-diagonal matrix units. The identity positions
give sums over slices of rank at most two. For negative $t$ the
operator is positive semidefinite.

The relaxation on sector weights alone admits a unit-mass vector
$Z\approx(0.326017500,0.663923257,0.008230450,0.001828794,0)$
with $a,b,d$ all tight at $D=0$. The next grid point
$t=0.497912482979$ has $c(t)\cdot Z<0$. This vector cannot be
realized by a physical input, since equality for $d$ would force
$P_2=0$. Thus it limits this particular scalar calculation.

## Reproduction

Run in the unpacked directory with Python, NumPy, python-flint and
assertions enabled.

    python -B verify_even.py
    python -B verify_single.py
    python -B match_even.py --plain
    python -B audit_even.py
    python -B check_even.py
    python -B sector_three.py

The first three verify all three full identities and the comparison.
The modular audit independently contracts $24^5$ ordered words at
each of three primes. The next program checks the example and twelve
complex controls. The last uses only standard Python. It also checks
the interval 0.497912482973 without the comparison. For (2)–(3)
the earlier signed input requires the signed replay described in [verification.md](../verification.md).
The theorem (1) is independent of that input.

SHA-256 of even4.npz is
`416bf0e496fee8f0ead026505914cc906cd2240defb6b7d36429ee8364ffbee7`.
