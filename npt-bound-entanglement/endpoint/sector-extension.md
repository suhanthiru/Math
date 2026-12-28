# Combining the signed bound with the one-identity inequality

28 December 2026. This calculation applies to **all** complex four-qutrit
matrices C of rank at most two. For the Werner state with numerator
$I+\alpha F$, it proves four-copy undistillability for
$$
            -0.497912279097\ \le\ \alpha\ \le\ 1.                  \tag{1}
$$
The gain in $t=-\alpha$ over [the earlier signed extrapolation](../draft.md)
is only $2.2892\cdot 10^{-9}$. A further consequence at the endpoint
is a smaller search interval for a possible negative minimum.

Write $p=\|C\|_F^2$. As in [single-four.md](single-four.md),
$P_j$ is the squared Frobenius mass on exactly j local scalar
factors, and $D$ is the larger sum of determinants of the one-site
marginals of the two half-plane projectors. For rank below two take
any containing two-planes. If $p>0$, then
$$
 \boxed{q_4(1/2,C)>
     -0.004192511\,p+0.009403 P_2+0.007003 P_4
                 +0.0000033\,pD .}                              \tag{2}
$$
In the frame normalization $q_4/(2p)$ of the five-replica search, a negative minimum $-\mu$ must therefore
have $0<\mu<0.002096256$. The result does not exclude that
possibility.

## Five scalar coefficients

Set $s=4979/10000,\ r=2489/5000,\ \gamma=100000/7866333$.
By the [signed certificate](../combined.json) let $u$ be the
verified lower bound for $(q_4(s,C)-\gamma q_4(r,C))/p$.
The signed block comparison, using
[Tomar's data](https://doi.org/10.5281/zenodo.25668346), is essential
to this input. It is not valid to subtract scalar lower bounds.
Let $c(t)_j=(1-3t)^j$ for $0\le j\le4$, so
$q_4(t,C)=c(t)\cdot P$. Define rows
$$
 a=\frac{c(s)-\gamma c(r)-u\,{\bf1}}{1-\gamma-u},
 \qquad b=(2,-1,5/4,7/8,17/16).
$$
The signed result gives $a\cdot P\ge0$. The [one-identity
inequality](single-four.md) gives
$b\cdot P=q_4(1/2,C)+p-3P_1/2\ge pD/16$.

For a requested t solve
$$
       c(t)=A a+B b+g{\bf1}+d_2 e_2+d_4 e_4                       \tag{3}
$$
by matching entries $0,1,3$ first. Here $e_j$ is the jth
coordinate unit vector, starting at zero. For the two t of interest
$A,B,d_2,d_4>0$, so $q_4(t,C)\ge gp+BpD/16+d_2P_2+d_4P_4$.
The table shows rounded values. All bounds use rational comparisons.

| t | g | $B/16$ | $d_2$ | $d_4$ |
|---|---:|---:|---:|---:|
| 0.497912279097 | $1.40746\,10^{-13}$ | $3.42671\,10^{-8}$ | $4.88348\,10^{-5}$ | $3.61179\,10^{-5}$ |
| 1/2 | −0.004192510661 | 0.0000033030 | 0.00940357 | 0.00700351 |

This proves (2) and positivity at the left end of (1). The other
parameters follow by expanding each factor between the certified
endpoint and the identity. Identity positions give sums over fixed
row and column slices, preserving rank at most two. The lower-copy bounds follow by padding each slice with rank-one off-diagonal matrix units. Each contributes a factor of one. For negative t
the form is PSD on the whole space.

## Limit of the scalar argument

There is a nonnegative unit-mass vector Z supported on $0,1,3$
with $a\cdot Z=b\cdot Z=0$. Its nonzero entries are approximately
$0.328675,0.663872,0.00745335$. Thus (3) is optimal for the
relaxation $P\ge0,\ \sum P_j=1,\ a\cdot P,b\cdot P\ge0$ at
the indicated values of t. At $t=0.497912279098$ the value
$c(t)\cdot Z$ is strictly negative. This vector need not be the
profile of a matrix. It explains why increasing numerical precision
in this last calculation can give very little further gain.

## Reproduction

Run `python -B sector_extension.py` with standard Python and assertions
enabled. It reads four.json, neighbor.json and combined.json from
the same directory or its parent. It checks the cost arithmetic in
both inputs, reconstructs u, solves (3), verifies the strict
comparisons and checks the limiting profile with fractions. This
small script proves the scalar combination conditional on the
two earlier certificate replays. For those checks use the project
root scripts with [verification.md](../verification.md)
and the endpoint scripts with
[single-four.md](single-four.md). The corresponding strong certificate
is single_strong.npz, SHA-256
`3d0a01ae26562000373c990124081affbbf2af5dbbc23625e2af6d642554d961`.
