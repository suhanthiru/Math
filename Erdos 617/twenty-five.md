# The exclusion at 25 colors

**Research draft, 16 December 2026.** This uses the framework and notation of [the finite proof](finite-proof.md) with the changes through [the calculation for 23 and 24 colors](twenty-four.md). Here $r=25$, $w=24$. The two further arguments are [counting missed colors](skipped.md) and [covering missing pairs by stars and matchings](stars.md). The single script [verify25.py](verify25.py) contains the arithmetic. As in the earlier calculations the graph arguments require separate review.

## Order and edge induction

The [full-clique bound](full-lines.md) gives $2\le k\le12$ for the minimal example. At each index first rule out $25k+1$ vertices with the required edge cap. For later steps, retain $N_2\le48$ and $N_3\le73$ using the [two-pivot argument](two-pivot.md) and the auxiliary exclusion at 75. As in the calculation for 24 colors, include the extra check at $k=4$, $n=99$ in addition to the one at 100, giving $N_4\le98$.

For the indicated values of $k$ check an edge limit one less than the following floor on $25k$ vertices before using that floor.

| $k$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Edge floor | 1,351 | 1,732 | 2,055 | 2,354 | 2,654 | 2,954 | 3,254 | 3,554 |

The induction takes the existing lower bounds on an arbitrary $25$-set $U$ and increases them using (1) and (2) of [skipped.md](skipped.md) if an independent $k$-set outside $U$ is guaranteed. As before, this is guaranteed if $n-r>N_{k-1}$ or the minimum degree forces the cost of deleting $U$ plus the edge floor for independence $k-1$ to exceed the limit. At $W\ge15$ the code may omit (2). It always takes the first value allowed by its necessary tests as a lower bound.

## Enumeration

Retain the disjoint independent set tests, prefix tests, incidence bounds and the two calculations of the excess budget. For a visitor supported at a single nonlight pivot together with some light ones, when all visitors meet that nonlight pivot and $W_*\ge6$, take the bound on misses at the nonlight row to be 1 for a double, 5 for a triple, 9 for a quadruple when $W_*\ge10$, and the trivial row size minus one otherwise, always capped by this trivial bound. These are the same estimates as in [twenty-four.md](twenty-four.md). When $H_0\le14$ maximize their sum over the $m$ visitors with total surplus $H_0$ by adding one visitor at a time. Also retain the linear bound.

If $W_*\ge3$, doubles meeting a light pivot miss at most one member of their assigned nonlight row. When they miss one, at most $w-W_*$ members of the other row are missed, as proved in [skipped.md](skipped.md). Use the simultaneous light-target bound there to cap missing pairs on a nonlight row together with any of its marked doubles. In particular if the bound is strictly smaller than $W_*$ the enlarged row cannot reach size $r$.

In the detailed enumeration require $W_*\ge3$ and $H_0\le10$, returning a potential survivor if those conditions fail. Use **all** the doubles with a light partner as marks in the actual-cost calculation. For each trace left after the earlier tests, apply [the partner counts and the simultaneous bound](stars.md) across the nonlight rows. These give upper bounds $P_i$ on misses into each row, regardless of the number of visitors with larger supports. At a light row the matching test needs this estimate only when the row has at most one assignment. Then use the ordinary individual bound, including the improved one for triples.

Finally, for $x\ge0$, try each nonlight exceptional row in the matching and star argument. For unused light indices lower the threshold to at most three, checking the product or short-list condition for every pair. Test the final variant with two nonlight partners only for the last exceptional row, with all light rows unused and $D\le n_{\rm light}$ in that argument. Both tests are sufficient exclusions. No conclusions are drawn from a failed sufficient test. In particular the special cases for 24 colors are not used.

## Reproduction

Run **python -B verify25.py** with standard Python and assertions enabled. The enumeration is substantially longer than for 24 colors. It uses integer arithmetic and periodically clears the memoized quantities. The expected output covers 29 parameter sets, with 28,329 calls counted at the matching stage, 25,253 at the matrix stage, 4,555,122 traces and 34 exclusions by the final two-partner test. These are counts within the proof calculation. They do not enumerate edge colorings.

