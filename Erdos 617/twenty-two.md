# The checks for 21 and 22 colors

**Research draft, 15 December 2026.** Use the [finite proof](finite-proof.md), the [nineteen-color refinements](nineteen.md), and the [twenty-color tests](twenty.md). The new features are the degree estimate and random completion in [replacement.md](replacement.md), a bound for all-light configurations, and changes in how the program enumerates costs. The matching step uses only the case $H_0\le x$ of [the matching note](adaptive.md). No special cases are assumed in the program.

## Induction

By [the packing bound for full lines](full-lines.md), $k<r/2$ in a minimal obstruction. Thus for both orders the main exclusions reach $k=10$. As in the twenty-color note, use $N_2\le2r-2$ from [the two-pivot proof](two-pivot.md). After excluding orders $3r+1$ and $3r$, use $N_3\le3r-2$. At order $jr$ the following edge floors are checked in sequence, each after the main exclusion at $jr+1$.

| $r$ | $j=4$ | 5 | 6 | 7 | 8 | 9 |
|---:|---:|---:|---:|---:|---:|---:|
| 21 | 967 | 1211 | 1431 | 1642 | 1852 | 2062 |
| 22 | 1057 | 1327 | 1578 | 1808 | 2039 | 2270 |

Each is verified by taking the edge limit one less than the displayed number. The cap at $4r$ is one less than the first entry in each row, so this test yields $N_4\le4r-1$. The main exclusion at the next index may use all the preceding auxiliary tests. Every decision to raise the lower bound $W_*$ on missing pairs among $r$ points uses the hypotheses in Section 4 of the finite proof and then (1) of [the replacement note](replacement.md).

## All private cliques have size $w=r-1$

When every $d_i=0$ and $W_*\ge6$, every visitor has support size at least four. The double case is excluded by the product bound, and for a triple all three lists have length at least six, contradicting the three-list condition in [the nineteen-color note](nineteen.md). Thus $H_0\ge 2m$, where $m$ counts the visitors. At least $(3m-H_0)_+$ visitors have support size exactly four.

For each such visitor take the minimum possible excess over degree $s-1=w+a$ as obtained by `hprice` in the twenty-color check. With list lengths $p,q,u,l$ this lower bound before minimization is
$$
                         (3w-a-p-q-u-l)_+ .
$$
Indeed the contacts to the four disjoint private cliques already give this bound. Try lengths from $W_*$ to $w-1$, with $p$ smallest, subject to the disjoint-pair inequality from the twenty-color note. This accounts for `four_price` and the comparison with the excess budget in `feasible`.

## General cases

* The first completion check takes all light cliques at once if they are a nonempty proper subset. It uses the full excess budget $E'$ to upper-bound private excess on those cliques. In the trace enumeration a second check first subtracts the direct costs on all other rows. These costs come from the non-transfer test on their own assigned visitors and private members, as required in [the replacement note](replacement.md).
* For the preliminary row prices, fix $c,h,z$ at a row. The $z$ marked doubles contribute zero support surplus. The remaining $c-z$ visitors have individual surpluses in $[0,k-2]$ summing to $h$. Enumerate the partitions of $h$ into $c-z$ parts with zero allowed, take the same miss caps as before, and minimize the coarse price. This also explains the rejection $h>(c-z)(k-2)$.
* The dynamic program `plan` keeps the minimum cost for each total visitor count, surplus and marked count after processing a prefix of the rows. It discards a state if the remaining rows cannot reach the required lower bound in any of $c,c-h,z,h$, even with the separate maximum on each remaining row. The final totals of $c,c-h,h$ must equal $m,m-H_0,H_0$.
* For the preliminary prices use exactly the required number of marks, as before. For the finer tests there is a preliminary pass allowing a range of marks, followed by the detailed restrictions as in the earlier checks. Write $A$ for all light incidences in the direct test, or for the sum of light incidences capped separately at $W_*$ per light row in the transfer test. When $W_*\ge3$, at most $A$ marks are retained and at least $(A-3H_0)_+$ are available. When $W_*\ge6$ the lower bound improves to $(A-2H_0)_+$, since triples cannot have three light supports and $d\le 2(d-2)$ for support size $d\ge4$. These are relaxations of the requirements used in the detailed tests.

The program raises an error if any configuration survives. The counters headed `Matching, matrix, traces` count parameter vectors reaching the matching check, those reaching the joint row enumeration, and the traces on which the joint tests are applied. The arithmetic does not formally verify the graph reductions.

## Execution

Run `python -B verify22.py 21` for 21 colors. The validated run had 20 parameter sets and counter values 29, 26, 304. The identical script is [verify22.py](verify22.py).

Run `python -B verify22.py 22` for 22 colors. The run passed 21 parameter sets and the counters were 157, 149, 2,834. Running `python -B verify22.py` tests both orders in turn.
