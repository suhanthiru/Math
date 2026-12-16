# Matching tests with partially filled rows

**Research draft, 15 December 2026.** This note uses the notation of [the finite proof](finite-proof.md) and the matching idea from [one unrestricted row](one-row.md). For a graph of order $kr+x$ and independence at most $k$, write $w=r-1,\ b_i=1+d_i,\ |C_i|=r-b_i$. We assume $x=0$ or $1$, no clique of size $r$, and at least $W_*$ missing pairs on any $r$ vertices.

## A matching test

Choose any pivot as the exceptional one. Leave all other rows with their private cliques. One may first discard at most $x$ visitors. Place some remaining visitors in sets $X_i$ outside the exceptional row, using $a_i=|X_i|\le b_i$. These sets are disjoint and disjoint from every private clique. Write $h_i=b_i-a_i,\ t_i=h_i+1$. Let $Y$ be everything still present outside the $C_i\cup X_i$ for the nonexceptional $i$, including the exceptional private clique. Thus $|Y|\ge r+\sum_i h_i$.

For a missing pair in $Y$ consider the nonexceptional pivots in the union of its supports, called its affected indices. One may omit the exceptional pivot and must be unable to retain the unaffected pivots and complete the affected ones from their private cliques avoiding both endpoints. Indeed this would give $k+1$ independent points.

Suppose there are at most two affected indices. Choose nonnegative integer thresholds $S_i$ such that for distinct nonexceptional indices
$$
              (S_i+1)(S_j+1)>w+d_i d_j.                   \tag{1}
$$
At some affected index $i$, at most $S_i$ points of $C_i$ avoid both endpoints. Otherwise the cut bound allows completion. Give the pair label $i$. Its endpoints have at least $|C_i|-S_i$ contacts in $C_i$ between them.

We can accommodate one exceptional point in $Y$, with more supports. For a missing pair involving that point use thresholds $S'_i\ge S_i$. For every possible affected set $I$ for such a pair require
$$
           \sum_{\{i,j\}\subset I}
              \frac{w+d_i d_j}{(S'_i+1)(S'_j+1)}<1 .     \tag{2}
$$
Use the same rule to label that pair with these new thresholds. This follows by choosing representatives independently and uniformly and bounding the expected number of conflicting edges. In a matching at most one edge uses these thresholds. In the ordinary case take $S'_i=S_i$.

Let $p_i$ bound the sum of the miss counts of the $a_i$ visitors in $C_i$. A matching of size $t=t_i$ with label $i$ would imply
$$
 w\le p_i+B(a_i)-T(a_i+2t,k)+t(b_i+2)+(t-1)S_i+S'_i .      \tag{3}
$$
In fact use the lower bound $w(a_i+2t-b_i)$ on missing pairs in $C_i\cup X_i$ together with those $2t$ endpoints. There are at most $p_i+t|C_i|+(t-1)S_i+S'_i$ missing pairs meeting $C_i$, and at most $B(a_i+2t)-T(a_i+2t,k)$ among the remaining points. Substitute $a_i+t=b_i+1$ to get (3).

Suppose (3) fails for every nonexceptional $i$, with $2h_i+1<w$. By Tutte–Berge, for each label one can delete $z_i\le h_i$ points leaving at most $(2h_i+1)(h_i-z_i)$ missing pairs of that label, as in [the one-row proof](one-row.md). Deleting the union leaves at least $r+\sum_i(h_i-z_i)$ points. If some $h_i>z_i$, this contradicts the lower bound on missing pairs. Otherwise at least $r$ points form a clique, also impossible.

### Applying the test before the detailed visitor enumeration

For support surplus $H_0\le x$, discard the possible triple. Put just the doubles avoiding the exceptional pivot into the $X_i$, using the smaller of their two miss counts to decide where to place them. Their total number is between $m-H_0-f_*$ and $m-f_*$ for $f_*$ the exceptional pivot incidence. For each $a_i$ the ranked estimate of [the nineteen-color note](nineteen.md) bounds $p_i$ using only partners among the nonexceptional indices. For a prefix of length $a_i\ge b_i$ one needs
$$
 p_i+B(a_i)-T(a_i,k)\ge\max(W_*,w(a_i-b_i)).
$$
If the first failure occurs by $b_i+1$, the test can use the preceding values as the only options. Try the largest integer $S_i$ for which (3) fails when $S'_i=S_i$.

If $H_0=x+1\le2$, account separately for one quadruple when $H_0=2$ by discarding it and using the preceding test. Otherwise all supports of size above two are triples. Keep just one such triple as the exceptional point, choosing a triple incident to the exceptional pivot if one exists. The total number of assigned doubles is $m-f_*$ less the number of triples avoiding the exceptional pivot. Thus the retained triple affects three nonexceptional indices if that total is $m-f_*-H_0$, and two otherwise. Allow all such choices consistent with the incidence upper bounds. One more index may be affected by its partner in a missing pair. Enumerate $S_i$ satisfying (1) and use the largest $S'_i$ permitted by failure of (3) in (2). A failed search gives no rejection.

## Five configurations at order 20

Here $r=20$, $w=19$, and all assignments mentioned first are the initial assignments by least miss count. The additional matching test is free to use just a subset of these. In the following cases use the last pivot as exceptional. A light partner means a partner with $d=0$, so a double meeting it has at most one miss in its other row since $W_*\ge3$.

### Five pivots, no support above two

Here $m=14,\ x=0$. The first three deficits are zero. In each of their rows take $a=0$, $t=2$, $S=6$. This makes the right hand side of (3) equal to 18. Call the fourth and fifth pivots $j$ and $l$, respectively. Only row $j$ still needs a choice of $X_j$. Write $g$ for the cut size between their private cliques.

* For $(d_j,d_l)=(2,7)$, the incidences are $(f_j,f_l)=(8,13)$. The one double avoiding $l$ is assigned to $j$ with a light partner. Two more assigned to $j$ have partner $l$. Use these three points. Each of the latter misses at most four in $C_j$. If both miss four, we have $g\ge16$, and their misses in $C_l$ are at most $g/4$. By (4) of [the nineteen-color note](nineteen.md) on those two doubles,
$$
               g+2(15-g/4)\le19+14+1=34 ,
$$
impossible. Thus $p_j\le1+7=8$, $a_j=3,\ t_j=1,\ S_j=2$ work. The right hand side of (3) is at most $8+3+5+2=18$.

* For $(d_j,d_l)=(3,6)$ the incidences are $(10,11)$. All three doubles avoiding $l$ are assigned to $j$ with light partners. Of the seven having supports $j,l$, two are assigned to $j$ and five to $l$. **At least one of the two misses at most two in $C_j$**. To see this, suppose both miss at least three. For either of these doubles let the misses be $p\le q$. Then $3\le p\le\sqrt g$ and $p+q\le p+g/p\le3+g/3$. Its loss $w-p-q$ is at least $16-g/3$.
  
  For each of the other five the larger miss count is at most 15, since the double sees the pivot of $C_j$. For $g<15$ the sum of the two miss counts is at most 15, for $15\le g<30$ at most 16, and for $g\ge30$ at most 17. For the first two ranges separate smaller count zero or one from smaller count at least two, in which case use $2+g/2$. In the last range separate smaller count at most two from larger values, using $3+g/3$ and $g\le37$ for the latter. All seven doubles together have at most 12 missing pairs by triangle-freeness of their missing graph. Consequently in the three ranges respectively,
$$
             49=19+18+12\ \ge\ g+2(16-g/3)+5c,
                  \qquad c=4,3,2 .
$$
  Each lower bound is at least 52. This proves the assertion. Use the three light-partner doubles and the guaranteed fourth point, giving $p_j\le5,\ a_j=4,\ t_j=1,\ S_j=2$. The right hand side of (3) is at most $5+6-1+6+2=18$.

In both cases (1) holds, since $3\cdot7>19$ and all but one of the nonexceptional deficits vanish. Every remaining point outside the exceptional clique in $Y$ is a double touching the exceptional pivot.

### Six pivots, one extra vertex

Here $x=1$, and $f_*=15$. In either configuration take $a=0,\ t=2$ on each row of deficit zero.

* For $d=(0,0,0,0,1,8)$, $m=16,\ H_0=2$. The row of deficit one was assigned exactly two doubles, one with a light partner. These include the unique point of support above one avoiding the last pivot. Use both, with $p\le1+4=5,\ a=2,\ t=1$. All larger supports contain the last pivot. Discard the quadruple or one triple, leaving at most one triple in $Y$. Use $S=4,\ S'=8$ throughout. For zero deficit the right hand side of (3) is $6+4+8=18$, and for deficit one it is at most $5+1+4+8=18$. Condition (1) holds, and (2) follows from $3\cdot19<9^2$. This covers both possible choices of the pivot excess vector.
* For $d=(0,0,0,1,1,8)$, $m=17,\ H_0=1$. All 15 visitors assigned to the exceptional pivot meet it, including the triple. Discard the triple. Each other row of deficit one receives one of the remaining two doubles avoiding the exceptional pivot. The partner has deficit at most one, so each such point has at most two misses at the receiving row. Use $a=1,\ t=2,\ S=4$ there and $S=4$ at the first three rows. Now $5^2>20$, and the right hand side of (3) is at most $2+2(4+4)=18$ at either row of deficit one.

The exclusions in this section are conditional on the indicated traces of the assignments. They do not by themselves enumerate the possibilities.

