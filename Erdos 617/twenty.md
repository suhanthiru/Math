# The 20-color calculation

**Research draft, 15 December 2026.** Use [the finite argument](finite-proof.md), including [the refinements for nineteen colors](nineteen.md). All tests here are additional necessary conditions, or weaker versions of earlier necessary conditions. The program [verify20.py](verify20.py) is self-contained. Its conclusions rely on the written graph arguments, including the cases at the end of [the matching note](adaptive.md).

## Order data

For $r=20$, [the full-clique bound](full-lines.md) gives $k<10$ in the minimal graph. Use $N_2\le38,\ N_3\le58$ as in [the two-pivot argument](two-pivot.md), together with the exclusions at $3r+1$ and $3r$. At orders $jr$ for $j=4,5,6,7,8$ the proposed auxiliary edge floors are
$$
                  881,\quad1103,\quad1295,\quad1484,\quad1674.
$$
Each is checked by excluding the preceding integer bound on the number of edges. The edge cap at $4r$ is 880, so the first auxiliary test gives $N_4\le79$. At each index the main test comes first, so the auxiliary tests at that index are conditional on its being smaller than the minimal one.

For the rest of the note $k$ denotes the current independence bound just as in the program. Use the finite argument's notation $w=r-1,\ |C_i|=w-d_i,\ f_i=1+d_i+a+v_i$, and the excess budget $E'$ after paying the baselines on all the private cliques. The order is $kr+x,\ x\in\{0,1\}$. We call a row light if $d_i=0$. A trace is a list of values $(c_i,h_i,z_i)$ giving the assigned visitor count, total support surplus and marked double count at each row. In the final simultaneous test all doubles with a light partner are marked.

## Preliminary filters

* We may generate the $v_i$'s from the right, in nondecreasing order within each block of equal deficits. If the last block has $b$ entries and $l$ entries precede it, the largest remaining value must be at least $\lceil(n-lU)/b\rceil$ when $n$ is the sum still needed and $U$ is the common upper bound.
* The sum of the two smallest pivot excesses is at least $\gamma-2a$, by nonnegativity of the common-neighbor count. When $\gamma\ge2a$, a visitor can be incident to at most one pivot of excess zero. In the simultaneous test the number of incidences with zero-excess light pivots is thus at most
$$
 \sum_i z_i+H_0-\#\{i:d_i>0,\ v_i=0,\ h_i>0\}.
$$
  Here $H_0$ is the total support surplus, so it bounds the number of visitors of support at least three. Each heavy pivot counted in the subtraction has a distinct assigned visitor of larger support, which cannot meet a zero-excess light pivot.
* In the three-list test, if either of the two largest available partner deficits used in the relaxation is zero, the corresponding actual miss count must still be at least $W_*$. Both possible orders are tried. We also use [the four-list test](four-lists.md). If $g=w+\max_{i\ne j}d_i d_j$ and all four miss counts are at least $p>0$, necessarily $100g>19p^2$.
* The functions for a single exceptional row, with or without an additional triple, apply [the matching test](adaptive.md). The slot count at each nonexceptional row bounds the number of doubles we can assign there. The program may skip tests if the parameter range is unsuitable. In particular the ordinary matching check requires $4\max d_i\le w$ on the nonexceptional rows, and the version with a retained triple uses $\max d_i\le2$. These suffice for $2h_i+1<w$ in that note, where $h_i$ there refers to the remaining deficit of the partly filled row.

## Reserving members of a private clique

Take a trace passing the earlier tests. Write $s_i=f_i-c_i$ for the remaining partner slots and $L_i=\max(0,w-d_i+\gamma-2a)$. At each private clique $C_i$ reserve $l_i$ members of largest above-baseline excess, or all the members if there are fewer. Denote the sum of these reserved excesses by $b_i$. Use the following charges against the budget $E'$.

1. At row $i$ include $b_i$ and the excess of each visitor assigned there.
2. For a double assigned to $i$ with partner $j$, add a fraction $1/s_j$ of the total **unreserved** above-baseline excess in $C_j$. Only $s_j$ visitors can use this fraction.

Write $P_y$ for the excess of visitor $y$ with this possible addition. The charges sum to at most $E'$. For a double with misses $p\le q$ at $i,j$ we have
$$
 \begin{aligned}
 e_0&=\max(0,w-d_i-d_j-a-p-q),\\
 P_y&\ge e_0+\min(1,(q-l_j)_+/s_j)
       \max(0,v_i-e_0,w-d_j+\gamma-2a-v_j-q-e_0).
 \end{aligned}
$$
This follows from Section 4 of the finite proof, since at least $(q-l_j)_+$ missed private members are unreserved. Here $u_+=\max(0,u)$. Round rates down in hundredths.

### First use

Take $l_i=1$ when $c_i>d_i$ and the following bound is positive, otherwise zero. Use $d_i+1$ visitors with a common upper miss bound $P$, taking $P=1$ if enough are marked, taking the double bound if there are enough doubles, and otherwise taking the largest bound for possible support sizes. The first missing pair argument of Section 4 gives
$$
 b_i+\sum_{y\text{ assigned at }i} P_y\ge\max(0,L_i-P-v_i).
$$
Indeed a single private excess is enough and our largest one dominates it. A second bound on the same sum comes from the cheapest required light and heavy partner slots using the displayed rate. If $h_i=1$ also include the least excess of the unique triple. Sum the larger of the two bounds at each row. The scaled tests that follow use a separate calculation as in [the nineteen-color note](nineteen.md).

### Second use

For $l=2,1,3,4$ take $l_i=l$ whenever $c_i>d_i$, zero otherwise. Reconstruct all possible multisets of support sizes with the prescribed trace. Use the rank bounds for doubles and the full-mark version of the conflict tests as in the finite proof. At fixed first miss count $p$, a double's price is minimized over partners with a spare slot in the relevant class and all feasible second misses. For support sizes three and four use the following extra lower bound. For each possible choice of partner deficits and other miss counts at least $p$, apply the three-list or unequal four-list test on positive miss counts. The cut upper bounds are $\min(w,p_i+p_j)+d_i d_j$. For a surviving choice of $t$ supports a lower bound on the excess is
$$
          \max\left(0,(t-1)w-a-\sum_{i\text{ on support}}(d_i+p_i)\right),
$$
by counting contacts to the cliques. Take the smallest bound, allowing zero at $p=0$ and for support sizes above four.

Sort the individual upper miss bounds, with the appropriate price table attached to each. For every prefix of length at least $d_i+1$ take a trial integer $b=b_i$. For a visitor in the prefix with $p>0,\ l_i>0$, each missed member has above-baseline excess at least $L_i-v_i-p-e_y$. The reserved members dominate the largest $\min(p,l_i)$ such costs. Thus
$$
          P_y\ge L_i-v_i-p-\lfloor b/\min(p,l_i)\rfloor .
$$
Take the larger of this and the price table value. Minimize the sum of these charges at a given total miss count by the same dynamic program as in Section 5 of the finite proof. Use also the pair, independent-color-class and random-permutation lower bounds there for the sum of charges on the prefix. The permutation bound uses no discount at marked vertices. Minimize over $b$ and the total misses, adding $b$ once and truncating the lower bound at $4w+1$. The remaining visitors still contribute their minimum prices. Take the largest lower bound obtained from any prefix or from just the prices of all visitors. Minimize over the support sizes and sum over the rows.

## Remaining traces

Every trace surviving these tests must satisfy the explicit conditions for one of the cases in [the matching note](adaptive.md). The labels 5A and 5B correspond to its two five-pivot cases. The label 6A covers both excess vectors at $d=(0,0,0,0,1,8)$ and 6B uses $d=(0,0,0,1,1,8)$. Only the conditions used in those proofs need to be compared. In particular in 6A the retained larger support can be one of two triples, and no specific number of light partners of the exceptional pivot is required.

Run `python -B verify20.py` with Python 3.11 or later. An unclassified trace or a surviving order profile raises an exception. The graph deductions and the final matching cases require mathematical review.
