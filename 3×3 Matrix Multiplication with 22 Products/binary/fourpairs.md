# The nineteen exterior pairs at a four-occurrence line

**Theorem over $\mathbb F_2$.** In every length-23 decomposition of the $3\times3$ trace tensor, let $L$ be a line with exactly four first factors, counted with multiplicity. Write $i$ for the nineteen products outside $L$. All three lists
$$
 ((A_i\bmod L)\otimes B_i)_i,\quad
 ((A_i\bmod L)\otimes C_i)_i,\quad
 (B_i\otimes C_i)_i
$$
are linearly independent. The four occurrences need not include a $W$ center. At a row line the conclusion is stronger than the bound obtained just by the tensor rank of the quotient.

For the third list use minimality of the full decomposition. When the line quotient has rank at least 19, the statement for each other list is immediate. A dependence would permit removing an exterior product after projection. By the [quotient table](README.md) the only remaining case is type 478. By a symmetry we can take $L=\langle e_{00},e_{01}\rangle$ and let $V$ be the whole top-row space. Set $p=e_{02}$.

### A row lemma

In **every** length-23 decomposition, the span of the pairs $(A_i\bmod V)\otimes B_i$ has dimension at least sixteen. Here one can include all 23 products, since those in $V$ contribute zero. The quotient rank is fifteen. If the span had that dimension, a basis chosen from the nonzero pairs would give an optimal rectangular algorithm. By the [slot-410 classification](rows.md), every simple point of this span is already in that basis. Thus all the other nonzero pairs are duplicates.

If $m$ first factors lie in $V$, there are $8-m$ extra pairs. The contribution to column zero of $C$ comes only from the $m$ row products and the repeated groups. Indeed the coefficient of each basis pair on column zero must be zero in the quotient. The $B$ directions in the repeated groups span at most $8-m$ dimensions since every such group uses one extra. This gives at most eight $B$ directions. The tensor restricted to that column has $B$-flattening rank nine, a contradiction.

### The first–second pairs

In the span of the first list in the theorem, quotienting by $V/L$ has image of dimension at least sixteen by the row lemma. Its kernel contains $p\otimes(e_2u^{\mathsf T})$ for all three-bit vectors $u$. These are the contractions by column zero of $C$ in the line quotient. They add three independent directions. This proves independence and also forces the dimension in the row lemma to be exactly sixteen whenever this line has four occurrences.

### The first–third pairs

Assume dependence. By the quotient lower bound of eighteen their span has dimension eighteen. Choose a basis from them. This gives a minimal type-478 decomposition by combining coefficients on $B$. The extra pair is simple and belongs to this span. The [row bound of six](rows.md) allows the direction $p\bmod L$ at most twice among **all nineteen** first factors. In particular the basis has that direction at most twice.

The [five-occurrence replay](README.md#five-missing-products-on-a-line) exhausts every relevant optimum. Its cutoffs all have three copies of that row direction, hence none is needed. The symmetry normalization preserves $V$ since it is the unique row space containing $L$. A transpose cannot stabilize this particular row line. The following independent test on the resulting lists applies to the indicated pairing.

| Copies of $p$ in the basis | Projected lists | Simple points in the paired spans, summed over lists | Possible extra distinct points |
|---:|---:|---:|---:|
| 0 | 1 | 18 | 0 |
| 1 | 16 | 288 | 0 |
| 2 | 180 | 3,420 | 180 |

For each nonzero first direction $x$ of the seven-dimensional quotient, project the paired basis by $x$ on the left and compute the kernel. Each nonzero kernel element gives one simple point with left direction $x$. The [replay](fourpairs.py) verifies that all extras in the last row are sums of the two basis pairs at $p$. An extra of that kind would give seven first factors in $V$.

The only remaining possibility is duplication of one of the eighteen pairs. In the full list write the two terms as $u\otimes b\otimes c$ and $v\otimes d\otimes c$, with $u+v\in L$. Their sum is
$$
 (u+v)\otimes b\otimes c + v\otimes (b+d)\otimes c .
$$
A zero product would violate minimality, and otherwise this gives five terms on the line, contrary to the [line bound](README.md). This proves the theorem.

### Replay

Use the [rank-15 rectangular proof](rows.md) as well as the five-occurrence test, then run the small final computation below. The output is compared with [the recorded counts and hash](proofs/fourpairs.json).

~~~
python -B rowcert.py
python -B replay.py --replay c478
python -B fourpairs.py
~~~

