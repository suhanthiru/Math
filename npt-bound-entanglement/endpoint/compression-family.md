# Failure of common-plane compression for every copy count from 14 onward

28 December 2026. An analytic counterexample to
[Mishra and Senthilkumar, Conjecture QC](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/compression-notes/NOTES.md#L45-L75).
This family is independent of the [32-copy example](compression-counterexample.md).
The rank-two matrices here have **positive** Werner value. Neither
the four-copy nor the all-copy endpoint inequality is decided.

## Result

Write $M(X)=X-\operatorname{Tr}(X)I/2$,
$q_n(C)=\langle C,M^{\otimes n}(C)\rangle_F$.
For each $n\ge14$ we construct a permutation-invariant rational
matrix $C_n$ of rank two with equal nonzero singular values. Put
$$
 r=\frac1{12}\left(\frac78\right)^{n-14},\qquad
 a=r^2,\qquad b=2^{1-n}/a .
$$
For **every** site s and every orthogonal projection P onto a complex
plane at s, extended by identities elsewhere, it satisfies
$$
   q_n(C_n)=2n(a+b)>0,\qquad
   q_n(P C_n P)>q_n(C_n)+\frac1{30}.                              \tag{1}
$$
In particular $q_{14}(C_{14})=791/1152$.
As n increases, $q_n(C_n)$ tends to zero. The minimum over all
compressions of $q_n(P C_n P)/q_n(C_n)$ therefore tends to infinity.
No constant independent of n can rescue the proposed inequality
even on equal-singular-value matrices of positive energy.
This ratio is unchanged by Frobenius normalization.

## Construction

For distinct letters $i,j\in\{0,1,2\}$, set
$v_i=|i\rangle^{\otimes n}$ and let $W_{ij}$ be the sum of the n
basis vectors obtained by replacing one i by j in $v_i$. Use
$$
 C_n=(r v_0+v_2)(r^{-1}W_{20}+W_{12})^*
        +(r W_{02}+W_{21})(r^{-1}v_2+v_1)^*.                    \tag{2}
$$
The two left vectors are orthogonal, as are the two right ones.
Both singular values equal $\sqrt n(r+r^{-1})$.
The matrix has just $8n$ nonzero entries.

Define $D(B,H)$ as the sum of the n tensors with H at one site
and B everywhere else, and put $E_{ij}=|i\rangle\langle j|$.
Expanding (2) gives four terms, each being the indicated scalar
times $D(B,H)$.

| Scalar | B | H | $q_1(B)$ | $q_1(H)$ |
|---|---|---|---|---|
| 1 | $E_{02}$ | $E_{00}+E_{22}$ | 1 | 0 |
| 1 | $E_{21}$ | $E_{22}+E_{11}$ | 1 | 0 |
| $r$ | $E_{01}$ | $E_{02}+E_{21}$ | 1 | 2 |
| $r^{-1}$ | $E_{22}$ | $E_{20}+E_{12}$ | 1/2 | 2 |

The four B matrices are pairwise orthogonal in the sesquilinear
form of $q_1$. In each row B is orthogonal to H for this same form.
Terms from different rows of the table remain orthogonal even
after an arbitrary common compression at one site. Indeed some
other site carries the two unmodified B matrices, since at most
three sites are excluded. Distinct summands within a row likewise
have an unmodified B against H at one of the two differing sites.
Consequently $q_n(D)=n q_1(H) q_1(B)^{n-1}$, proving the value
in (1).

## Uniform sign

Write $P=I-ww^*$ locally with $\|w\|=1$, $p_i=|w_i|^2$,
$x=p_0+p_1,\ z=p_2$. Define
$\eta(T)=q_1(T)-q_1(PTP)$. By the orthogonality just established,
the decrease on $D(B,H)$ equals
$$
 (n-1)q_1(H) q_1(B)^{n-2}\eta(B)+q_1(B)^{n-1}\eta(H).
$$
For a plane projector $E_{ii}+E_{jj}$, the decrease is
$-\tfrac12(p_i+p_j)^2$, since the two compressed eigenvalues
on the plane are $1,1-p_i-p_j$.
For $E_{01},E_{22}$ the decreases are $x-p_0p_1/2$ and
$z-z^2/2$. Finally both $T=E_{02}+E_{21}$ and its adjoint have
$\eta=1+z-|w^*T w|^2/2$, by expanding the squared norm and trace.
Thus $\Delta=q_n(C_n)-q_n(P C_n P)$ is exactly
$$
 -\tfrac12[(p_0+z)^2+(p_1+z)^2]
 +2(n-1)a(x-p_0p_1/2)+4(n-1)b(z-z^2/2)
 +(a+b)(1+z-|w^*T w|^2/2).                                     \tag{3}
$$
The coefficient of $p_0p_1$ after using
$p_0^2+p_1^2=x^2-2p_0p_1$ is $1-(n-1)a>0$.
Use $p_0p_1\le x^2/4$ and drop the final negative square. With
$x+z=1$ we have
$$
 \Delta\le A_n x^2+B_n xz+E_n z^2,\qquad
 \begin{aligned}
 A_n&=-1/4+(7n-3)a/4+b,\\
 B_n&=-1+(2n+1)a+(4n-1)b,\\
 E_n&=-1+2a+2nb .
 \end{aligned}                                                   \tag{4}
$$
In fact the bound is attained at any x,z by taking
$w=(\sqrt{x/2},-\sqrt{x/2},\sqrt z)$.

When n increases by one the factors a,b multiply by $49/64,32/49$
respectively. Each positive linear factor of n multiplying either
one in (4), or in $(n-1)a$, grows by a ratio at most $14/13$.
This proves the coefficient sign above and shows that all three
coefficients of (4) decrease for $n\ge14$. At 14 they are
$$
 (A,B,E)=(-311/4608,\ 775/4608,\ -569/1152).
$$
For $c=1/30$, $A+c<0$ and
$$
 (A+c)(E+c)-(B/2+c)^2=275177/141557760>0.
$$
The shifted quadratic is negative definite. Since $x,z\ge0$,
(4) is strictly below $-c(x+z)^2=-1/30$ for every n in the
stated range. This proves (1).

## Check

The proof uses only one-site calculations. To check its assembly from
the literal sparse matrices in (2), use Python 3.10 or newer, with
assertions enabled and qc_codes.py in the same directory.

    python -B check_qc_family.py

The check compares every coefficient in the complex biquadratic
on every site at $n=14,15,16,19,24,32$. All energy and sign
calculations use exact integers or rational numbers.

## Check by maximizing the quadratic directly

At 14 copies, substitute x = 1 − z into (4). The resulting concave quadratic attains its maximum at z = 1397/6724, where its value is −743573/20656128. Thus the increase for the displayed family is at least 743573/20656128, approximately 0.0360, for every n ≥ 14. The direction following (4) attains this bound at 14 copies. This additive estimate uses the scaling in (2).
