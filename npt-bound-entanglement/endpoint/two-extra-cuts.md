# Two more signs on the four equal replicas

Supplement to [five-replica-bound.md](five-replica-bound.md).
This document uses $t=-\alpha$ and the four-copy qutrit normalization
of that note. All matrices of rank at most two may be complex, with
independent range and co-range.

**Result.** The verified four-copy qutrit interval is
$-0.4999999\le\alpha\le 1$. See the final table for the
endpoint lower estimate and the strict margin. The exact endpoint
is open here.

For reproduction use this repository's endpoint directory with both
[five-certificate](five-certificate) and [five-extra](five-extra) present.
The verification uses the [binary64 error model](replay-five.md) and
the integer graded inequalities. The five replicas in the calculation
are auxiliary. The physical test uses four copies.

## Additional tests

Let $X=X_5$, $Y=X_4$ as in the note. Write $C_b$ for tracing the
distinguished final slot and dividing by $s=\sqrt{162}$. The output
$$
                       C_b X=P_a^{\otimes4}/s
$$
is a product of four identical projectors. Let $U_1,U_3$ be arbitrary
negative Gram tests on the four-slot cuts numbered 1 and 3 in the
table of the note. They now act on the words aaaA and aaAA, because
the fourth input letter is also a. Thus
$$
             \left\langle C_b^*\sum_{i=1,3}P_i^*U_i,X\right\rangle
                    \le 0 .
$$
In equation (3) of the note add
$b_0 C_b^*(P_1^*U_1+P_3^*U_3)$ to $B_5$. Also add the three
ordinary test matrices in offset.npz, divided by $b_0$, to
$F_5,g,h$, respectively. The gauge matrix is subject to the same
last-qubit subtraction as before. Use the resulting $g,h$ in
**all** the coefficient tests. The changes to $B_5$ from these
three free parameters need no sign. They are handled through (2)
in exactly the same way as the original parameters.

The recorded numerical search for these changes uses extra_cuts5.py,
polish_lift5.py and offset_pack5.py. The first step recovered the
two negative tests from a larger set of numerical multipliers.
The second minimized the sum of squares of the negative eigenvalues
after small scalar shifts. The checking procedure uses only the
resulting Gram columns and multiplier entries. It does not need
an optimization package, search logs or the discovery coordinate
system.

## Sharper error estimates

See [replay-five.md](replay-five.md) for the notation and arithmetic
model. The additional matrices are checked using the four-slot and
nested estimates there. The two extra Gram blocks use the same
normalization as $L_i,D_i$. The direct archive entries for the
three offsets are averaged over the stabilizer, with the same absolute
error allowance as for gauge entries. In [precise_cut5.py](precise_cut5.py)
the following changes apply only to the large cuts.

1. Check the sparse outer factor $U$ of every Gram matrix. With
   $w'$ the width of $U^\top$, the computed Frobenius residual for
   $U^\top U-I$ plus $3(w'+2)u\|U\|_F^2$ must be below $10^{-4}$.
   In particular $\|U\|_2<1.001$. In the two multiplications the
   error in each action of $U$ on a matrix $Z$ is bounded by
   $\gamma_{w+1}\beta(U)\|Z\|_F$. Propagating that error through
   the other action uses the bound on $\|U\|_2$, and forming each
   exact product uses the same bound. The quantities are checked with
   $w<50000,\ \beta(U)<200$. Including the Gram assembly and
   averaging, the previous whole-field error is replaced by
   $$
   1.1u\left(\sum_L o(L)
   \big[(2(w+1)\beta(U)+27)\|\widehat H\|_F+(14+l)p_H\big]^2
   \right)^{1/2}.
   $$
   This leaves slack for products of small errors, the measured
   norm deviation of $U$, and evaluation of the positive sums.
2. Use the actual sparsity of each orthogonal crossing matrix $T$.
   Let $w$ be the maximum of the row and column counts of nonzero
   entries. The error in a stored matrix has norm at most $wu$.
   Along each dot product all omitted exact zeros are also zero
   in binary64. Adding a zero needs no rounding allowance. Thus use
   $k(T)=(w+2)\beta(\widehat T)+w$. With $T_3,T_2$ the qutrit
   and qubit crossings, the crossing cost is
   $5.1u(4k(T_3)+k(T_2))$ times the measured field norm after
   inflation. This includes the factor $\sqrt{24}$ for selecting
   representatives and the products of the five error factors.
3. In compressing a crossed operator by a frame $J$, split a long
   inner product into contiguous chunks of at most 64 terms and
   add the partial products in a balanced binary tree. The longest
   product path has at most $w+1$ rounding stages, with
   $w=64+\lceil\log_2 d\rceil$ for inner dimension $d$, or
   the original row width of $J^\top$ when at most 96.
   Use $x=1.01(w+2)u\beta(J)$ in place of the longer dot bound
   in the two frame actions. This dominates $\gamma_{w+1}\beta(J)$.
   The further allowance for taking the Hermitian part and the
   division by $\sqrt{d(L)}$ are unchanged.

The script [verify_short5.py](verify_short5.py) recomputes all four
large cuts. It uses the 16 files in five-certificate and three files
in five-extra with their manifests. The required commands are

    python -B verify_graded.py
    python -B verify_short5.py

Keep assertions enabled and use a standard real binary64 build with
one BLAS thread as in replay-five.md. The relevant output is in
verify_short5.log.

## Verified result

The supplemental calculation gives
$$
 q_{1/2}(C)\ge-\frac{113}{4565000000}\|C\|_F^2
              >-0.0000000248\|C\|_F^2,\qquad
 q_{0.4999999}(C)>2\cdot10^{-10}\|C\|_F^2
$$
for every nonzero complex four-qutrit matrix of rank at most two.
Consequently the qutrit Werner state is undistillable from four
copies throughout
$$
                  \boxed{-0.4999999\le\alpha\le1}.
$$
The strict inequality on the right uses the same [integer graded
bounds](graded-four.md) as in the main proof. The first estimate
allows a small negative value at the endpoint. Neither nonnegativity
at the exact endpoint nor an arbitrary-copy result is asserted.

| Test | Blocks | Upper bound before metric correction, rounded up | Bound used |
|---|---:|---:|---:|
| $A_{\rm small}$ | 102 | 0.035509556 | 0.036 |
| $A_{\rm wide}$ | 102 | 0.779999700 | 0.79 |
| $H$ | 204 | 0.050120335 | 0.051 |
| $-B_5$ | 204 | $9.415674\cdot10^{-9}$ | $1.13\cdot10^{-8}$ |

The frame metric correction in the main replay remains valid.
For the final row the worst block has qutrit labels $(2,2,1)$
three times and $(3,2,0)$ once, and qubit label $(3,2)$.
The assembly and Gram defect allowances there were below
$1.405\cdot10^{-9}$ and $1.650\cdot10^{-12}$ respectively.
The total allowance across the calculation is taken block by block.

Use the last column of the table in the elimination argument of
five-replica-bound.md. With $z=113/10^{10}$ the wide test first
forces $\mu\le113/1590000000<0.002096256$. The small test then
gives $2\mu\le113/4565000000$. With $t=4999999/10000000$,
$(1-t)^3(1-2t)-16t^4\cdot0.0000000248$ exceeds $2\cdot10^{-10}$
by exact rational comparison.

