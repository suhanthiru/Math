# The checks for 23 and 24 colors

**Research draft, 16 December 2026.** This extends [the finite proof](finite-proof.md), including [the refinements for nineteen](nineteen.md), [twenty](twenty.md), and [twenty-one and twenty-two](twenty-two.md). The program [verify24.py](verify24.py) includes the earlier arithmetic and the changes below. Its conclusion depends on the written graph arguments.

## Induction

The minimal index is at most 11 by [the packing bound on full cliques](full-lines.md). Keep $N_2\le 2r-2$, $N_3\le3r-2$ after the required exclusions as in the earlier tests. For each $k$ in the table, following the main exclusion at $kr+1$, check the displayed edge floor on $kr$ points by taking an edge limit one smaller.

| $r$ | $k=4$ | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 23 | 1151 | 1456 | 1730 | 1982 | 2235 | 2488 | 2741 |
| 24 | 1249 | 1591 | 1889 | 2164 | 2440 | 2716 | 2992 |

For $k=4$ the floor exceeds the cap from other colors. For $r=24$ also exclude $4r-1$ at its own cap, to use $N_4\le4r-2$. Here the pivot tests use $x=n-kr=-1$ with its sign. In particular, the order bounds give $|N[X]|\ge r|X|+x$ for every nonempty independent $X$ by considering the common nonneighbors. This gives (3) of the finite argument as before. The matching tests requiring $x\ge0$ are disabled in this case.

When $q$ disjoint independent sets give the excess bound $q\lambda$, use it to update the upper bound on the number of edges in the sparsest other color, then update $q$ again. Include both parts of [the near-minimum packing estimate](near-packing.md) whenever their hypotheses hold. Iterate until no further increase occurs or the disjoint sets cannot fit.

## Light cliques

Write $d_i=w-|C_i|$, $w=r-1$, $H=H_0$ for the total support surplus and $W=W_*$ for the lower bound on missing pairs among $r$ points. The light rows are those with $d_i=0$. An all-light support cannot have size two when $W\ge3$, three when $W\ge6$, or four when $W\ge10$. For the last statement apply [the four-list test at ten](ten.md). If there are too few light indices for any all-light support, the sum of incidences at the other pivots must reach the number of visitors.

When $W\ge3$, doubles with a light partner are assigned to their nonlight row and miss at most one member there. For any $z>d_i$ of them at row $i$ it is necessary that
$$
            \max(W,w(z-d_i-1))\le z+B(z)-T(z,k).
$$
Use the first failing value to cap slots in the test of light incidences. Stopping that search above $2w+1$ and returning an unrestricted cap weakens the test.

Suppose just one index is nonlight, every visitor meets it, and $W\ge6$. A visitor with $u$ supports misses at most $w-d_i-1$ members there. Use the bounds 1 and 5 for $u=2,3$ and also 9 for $u=4$ when $W\ge10$. The list bounds still apply, since all products of different deficits are zero and every light list has length at least $W$. Use the least slope $L\ge0$ for which $1+L(u-2)$ dominates these bounds at the indicated $u$ and the unrestricted bound at $u=5$. The code may use a larger slope. For $m$ visitors this gives
$$
              \max(W,w(m-d_i-1))\le m+LH+B(m)-T(m,k).
$$

Use [random completion](replacement.md) at the $\ell$ light indices when $0<\ell<k$. As a second test for $W\ge6,\ H\ge2,\ \ell>2$, discard all visitors with support size at least four before completion. Try their unknown count $j$ from zero to $\lfloor H/2\rfloor$. The remaining order outside the selected cliques is $(k-\ell)r+\ell+x-j$, with at most $H-2j$ surplus left. Each trigger affects at most two light indices. Keep the original light incidence counts and above-baseline excesses as upper bounds. Use the new test only if it suffices for all $j$. The added-edge test is disabled at order at most $(k-\ell)r$.

## Combining the two directions of a cut

In the simultaneous test of row counts, take a nonlight row $i$ where all $c$ assignments are doubles, exactly $z$ with light partners. If $\gamma\ge2a$, two pivots of zero excess cannot have a common neighbor. The marked doubles assigned to other rows avoid this pivot, so there can be at most $m-f_i$ of them.

For a nonlight partner $j\ne i$ at least $L=(f_i+f_j-m-H)_+$ doubles have that pair of supports. Suppose exactly $n$ are assigned to $i$. There are at least $u=(L-n)_+$ in the reverse direction and we need
$$
 n\le f_j-c_j,\qquad n\ge L-c_j+z_j+\mathbf{1}_{h_j>0}.
$$
Indeed at least one assignment at $j$ is not a double when its surplus $h_j$ is positive.

For every $t$ from one to $\min(3,n)$, use [the cut calculation](oriented.md) with $t$ doubles assigned to $i$ and $u$ in the reverse direction. Use $|A|=t$ in place of 3, hence $w+d_i+1-2P-2t$ in the matched reverse pair estimate, and $\lfloor t^2/4\rfloor$ as the largest possible number of missing pairs among the $t$. For $j_0$ missing pairs use the $j_0$-th smallest additional loss as before. This gives an upper bound $U_t$ on misses in $C_i$ plus missing pairs inside the $t$-set.

For the full group of $n$ let $P_n$ count misses and $M_n$ count missing pairs among the group. Average over a uniformly chosen $t$-subset for $n\ge2$ to obtain
$$
 \frac tn P_n+\frac{t(t-1)}{n(n-1)}M_n\le U_t,\qquad
 P_n+M_n\le\frac{n(n-1)U_t+t(n-t)\lfloor n^2/4\rfloor}{t(n-1)}.
$$
Use $U_1$ directly if $n=1$. Take the minimum with the earlier group estimate. Start with $B(c)+z$ possible missing pairs and add the bound for each nonlight partner group less $B(n)$. Maximize over distributions of $c-z$ among those groups. If $c>d_i$ this must reach at least $\max(W,w(c-d_i-1))$.

## Enumeration details

The program first rejects partial choices of pivot excesses $v_i$ using optimistic costs. For fixed $v_i$, allow $d_i$ assignments for free with zero surplus. Above that count, try each multiset of support sizes up to the available surplus. Apply the rank bounds and the group bound on total misses for doubles, ignoring marks. In order of increasing miss bounds, apply the prefix inequalities of the finite proof. On a prefix use the smaller of the sum of its bounds and the sum of all row bounds reduced by applying the group ceiling on the doubles. Use the least required number of missing pairs to bound the edges in the prefix and omit the discounts on marked visitors. In particular the first $d_i+1$ assignments give a lower bound $L-p_{d_i+1}-v_i$, where $L=(w-d_i+\gamma-2a)_+$ and the $p$'s are the sorted upper bounds. For each count retain a cost only if cheaper than every option with smaller surplus at that count. If a count has no admissible option even at the largest $v_i$, no larger count is possible. Any subset of a realization must pass these tests, whose bounds only get easier as $v_i$ increases at this step.

Partial choices fix the largest deficits first. For the unfixed indices let $b$ be their largest deficit and $s$ the sum of their pivot excesses. The available budget is at most
$$
 E-w\lambda+\sum_{\rm fixed}d_i v_i+bs
$$
provided $(b-d_i)v_i$ is added to the price on each unfixed row. Try each unfixed weight up to the available upper bound and take the least price for each count and surplus. Sum these estimates over rows by a recursion requiring at least $m$ visitors with surplus at most $H$. This allows the free option even when the actual count is smaller than $d_i$. All prices are nonnegative so the recursion can stop when it reaches the visitor target. After fixing the weights revert to the detailed tests on counts, marks, surplus and excesses. The simultaneous enumeration of all rows is needed only if $W\ge3$ and $H\le5$ for these orders.

## Reproduction

Run `python -B verify24.py` from this directory. One can append the argument `23` or `24` to test just one order. The run applies 25 parameter sets in each order. The counters, in the order of the program, were

| $r$ | Matching | Matrix | Traces | Further exclusions in [oriented.md](oriented.md) |
|---:|---:|---:|---:|---|
| 23 | 1,173 | 941 | 44,339 | None |
| 24 | 6,536 | 5,464 | 292,635 | 68 in test 3 and 131 in test 5 |

An exploratory check with memory and timing diagnostics also allowed one additional test for seven pivots. That test was never used and was removed from the reproduction script.

