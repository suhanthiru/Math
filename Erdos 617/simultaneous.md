# Matchings across several rows at once

**Research draft, 16 December 2026.** This test concerns the [finite count](finite-counts.md). An assignment to one row cannot also be an assignment to any other row. That disjointness permits a single matching bound on obstructions coming from any number of rows. This extends the [variable matching argument](variable-matching.md).

Write $B(t)=t(t-1)/2$, $w=r-1$, $W_*$ for the lower bound on missing pairs on an $r$-set, and $T(t,k)$ for the complementary Turán minimum. Retain the private cliques $C_i$ of size $w-d_i$ and assignments $X_i$ of size $c_i$. Write $Y_i=C_i\cup X_i$, $P_i$ for the bound on the assignments' total misses in $C_i$ and $M_i$ for an upper bound on all the missing pairs in $Y_i$. Assume $w\ge23,\ W_*\ge8$.

## Giving a label to a missing pair

Consider any missing pair in $Y_e$ of either kind.

* A private member and a double or triple assigned at $e$.
* Two doubles assigned at $e$.

Among the supports other than $e$, there are at most two distinct indices $i$. Call these the possible labels of the pair. With just one index $i$, the list of members of $C_i$ avoiding both endpoints is empty. With two different indices $i,j$, the lists must be joined completely. Otherwise the pair would extend with representatives from the lists and the unaltered pivots to an independent set of order $k+1$. Thus their sizes have product at most $w+d_i d_j$.

Take integer thresholds $s_i$ on the list sizes. It suffices that each nonlight threshold is at least two, each light threshold is three, and
$$
             (s_i+1)(s_j+1)> w+d_i d_j
$$
for any two nonlight indices. For example use $s_i=\lfloor\sqrt{w+d_i^2}\rfloor$ there, by Cauchy–Schwarz. If a light index is involved, the [short-list bound](skipped.md) permits the specified thresholds even without the displayed condition. For two lights one of the lists has size at most three. For one light, if its size $a$ is at least four and the other size $b$ is at least three, then $ab>a+2b+1$ as required to rule this out. Choose one label with list size at most its threshold.

At a light label at most two pairs are possible **in total**, and at most one for $W_*\ge10$. This follows from the star argument in [the missed-color note](skipped.md) for threshold three. In particular a star with two edges would require $W_*\le 3+3+3=9$, and three edges would require $2W_*\le 3\cdot3+6=15$. Write $L$ for the resulting total upper bound on pairs with light labels.

## The global matching bound

For a nonlight label $i$ take $u_i$ least such that either $u_i=f_i-c_i$, or the following inequality holds at $v=u_i+1$, $n=c_i$ and $m=n+2v$.
$$
 \begin{aligned}
 &v(w-d_i+s_i)+
 \min\big\{P_i+B(m)-T(m,k),\
         M_i+B(m)-B(n)-T(2v,k)\big\}\\
 &\hspace{18mm}<\max\big\{w(m-d_i-1),\
                                 W_*{\bf1}_{m>d_i}\big\}.
 \end{aligned}                                                    \tag{1}
$$
Every pair with this label includes a visitor meeting pivot $i$ but assigned elsewhere. Thus a matching of such pairs has at most $f_i-c_i$ members. A matching of $v$ members has $2v$ endpoints disjoint from $Y_i$, even if the pairs lie in several different rows. Add all endpoints to $Y_i$. The first term in (1) pays for the misses from the endpoints to $C_i$, since the two missed lists of each pair intersect in at most $s_i$ points. The other term covers every remaining missing pair as in the variable matching estimate. Thus (1) rules out this matching. It follows that
$$
     \sum_e \nu_e\le U:=\sum_{i:\ d_i>0} u_i,                     \tag{2}
$$
where $\nu_e$ is the matching number on the pairs in $Y_e$ with nonlight labels. Indeed take a largest such matching from **each** row. They are disjoint because the rows are disjoint. Then separate their union by label and use (1).

## Counting the light labels needed in one row

Fix $Y_e$, write $n=c_e$, $d=d_e$, $R=\max(W_*,w(n-d-1))$ for $n>d$. For $n\le d$ take the trivial bound zero. Enumerate a possible multiset of support sizes among the assignments, consistent with mark count and total support surplus. Let $m$ count the doubles. Of the $n$ assignments let $q$ have either two or three supports. Give these $q$ assignments bounds $p_1,\ldots,p_q$ on their individual misses in $C_e$, from the usual caps including the rank bound on ordinary doubles. The other assignments have a bound $D$ on their total misses, taking the minimum of $P_e$ and the sum of their individual upper bounds. We ask for a lower bound on the light-labeled pairs in this row assuming $\nu_e\le u$.

First consider only missing pairs with a private endpoint. At least $R-B(n)+T(n,k)-D$ of these pairs have labels. By the bipartite matching theorem the graph on such pairs with nonlight labels has a vertex cover of size at most $u$. List the $p_j$ in nonincreasing order. At most
$$
           \max_{0\le a\le\min(u,q)}
                \left(\sum_{j\le a}p_j+
                      \sum_{a<j\le q}\min(p_j,u-a)\right)
$$
pairs are covered, since $a$ covering assignments and at most $u-a$ private vertices suffice, and choosing the largest bounds for the first $a$ maximizes this expression. Subtract this to obtain a lower bound on light-labeled pairs.

For a second bound include all the pairs with labels. There are at most
$$
                        D+B(n)-B(m)
$$
unlabeled pairs. In the graph of pairs with nonlight labels the degrees are at most
$$
    \Delta=\max\{q,\ \max_{\rm doubles}(p_j+m-1),\
                                     \max_{\rm triples}p_j\}.
$$
By Tutte–Berge there are some $a$ vertices, $0\le a\le u$, whose removal leaves at most $(u-a)(2u+1)$ of these pairs. Indeed after the removal the component orders have sum of integer half-orders at most $u-a$. Each component of integer half-order $z$ contributes at most $z(2z+1)$ pairs. Consequently light labels are needed at least
$$
       \min_{0\le a\le u}
       \Big[\max\{R-a\Delta,\ R_a\}-
               D-B(n)+B(m)-(u-a)(2u+1)\Big]                    \tag{3}
$$
times, where $R_a$ denotes the same missing-pair floor at $n-a$ in place of $n$, using zero when $n-a\le d$. For $R-a\Delta$ count all pairs in the original row and charge the removed nonlight pairs by the degree bound. For $R_a$ count just the remaining vertices.

Take the larger of these bounds and zero, minimize over the support multisets, then minimize the sum across rows over nonnegative integers $u$ with total $U$ from (2). This last minimum is an ordinary dynamic program. If it exceeds $L$, the row choices are impossible. Allowing $u$ larger than the actual matching number anywhere only weakens the estimate.

## An earlier test on a single row

The same proof gives a less expensive necessary test before all rows are known. In any actual row $e$ let $l_e$ count the pairs with light labels. Then
$$
       \sum_e \big((L+1)(\nu_e-u_e)+l_e\big)\le L .               \tag{4}
$$
At a fixed support multiset, use (1) with just its first upper bound and the preliminary $P_e$ to obtain an upper bound on $u_e$. Using preliminary miss caps in the two lower bounds above, find the first $v$ at which the lower bound $l$ for light labels is at most $L$. Only $0\le v\le q$ is needed, since each labeled pair touches one of the $q$ assignments on two or three supports. If no such $v$ is found, one can use the trivial lower bound zero on $(L+1)\nu_e+l_e$. Otherwise a valid lower bound is $(L+1)v+l$. Indeed $\nu_e<v$ is excluded, $\nu_e=v$ requires the stated light labels, and any larger $\nu_e$ suffices on its own.

Subtract $(L+1)$ times the preliminary upper bound on $u_e$ to get the stored lower bound on the summand in (4). Minimize this signed value when merging possible multisets, just as for other costs. The search may now minimize suffix sums of this bound. It may also add the inequality with any nonnegative multiplier to the existing linear cost inequalities, increasing the corresponding threshold by that multiplier times $L$. Neither operation assumes that the minima for different estimates come from the same choices.
