# Removing full rows from a family of independent pivots

**Research draft, 15 December 2026.** A reduction for Erdős 617. The induced independence bound obtained here is useful because it comes with a set of pivots at which all remaining vertices have just one or two contacts. This uses [Larmer's line argument](https://github.com/jacklarmer/erdos-617/blob/main/eight.md) and the extension idea of [the grid obstruction](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff/proof/grid-obstruction.md).

Suppose $r\ge7$ and there is an $r$-coloring on $r^2+1$ vertices in which each color graph has independence number at most $r$. For each color separately remove redundant edges until removing any further edge would increase its independence number beyond $r$. Leave unused edges uncolored. The color graphs remain edge-disjoint. If $W(U)$ counts the pairs in $U$ absent from one specified color, then $W(U)\ge(r-1)T(|U|,r)$, by the complementary Turán bound in the other colors. In particular there is no monochromatic $(r+1)$-clique, and in the color of a full clique of size $r$ an outside vertex has at most one neighbor on it.

## Claim

For any remaining monochromatic $r$-clique $F$, there is another color $G$ for which at most $r$ points have two $G$-neighbors in $F$. **Every** such $G$ has a full clique, and **all its full cliques are isolated components**. All full cliques of $G$ meet $F$ in one point each.

In particular the following configuration exists. Let $k$ be $r$ minus the number of those components. There are $kr+1$ points on which $G$ has independence number $k$ and no clique of size $r$. The $k$ remaining pivots of $F$ form an independent set. Every point outside those pivots has one or two neighbors among them, and at most $r$ points have two.

To start, a full clique exists by the [packing bound for color classes](full-lines.md) in the least frequent remaining color. That proof needs only the displayed bound on $W$, so uncolored pairs cause no problem. Every point outside $F$ sees each of the $r-1$ other colors on its edges to $F$. At most one of them appears twice. There are $r(r-1)+1$ such points, so some other color has at most $r$ points seeing it twice.

## Proof of the claim

Fix any such $G$. Start with all $r$ pivots and the full graph. At a stage with $h$ pivots, the remaining points number $hr+1$. Their supports are the pivots in their closed $G$-neighborhoods, of size one or two. For **every proper subset** $S$ of the current pivot set, the points with support contained in $S$ have independence number at most $|S|$. Initially one can append the unused pivots to check this. We only require the assertion for proper subsets during the procedure.

For $h\ge3$ the points supported on just $i$ form a clique $C_i$. Write $b_i=r-|C_i|$ and let $m$ count the points supported on two pivots. Thus $\sum b_i=m-1$. While $m\le h$, there is some full $C_i$. Remove this clique including its pivot. In the remaining supports simply erase $i$. No support becomes empty. The assertion on proper subsets is preserved. Indeed for a proper subset $S$ of the new pivots the points in question, together with $C_i$, had supports in the old proper subset $S\cup\{i\}$. An independent set of $|S|+1<r$ among the surviving points could be extended by some member of $C_i$, contradicting the old assertion.

Suppose first that at some step no double support uses the pivot being removed. That pivot has no neighbors outside its clique even in the original graph. In particular it had no neighbors in previously removed cliques, since each earlier clique contained only points supported on its own pivot at its time of removal. It follows that outside the present clique the independence number is at most $r-1$.

This makes the clique an isolated component of $G$. In fact a critical edge going out of any full clique would have an independent set of size $r+1$ after its deletion. The set would have to contain the two ends and no other clique member, giving $r$ independent points outside. After removing the isolated component, the independence number is at most $r-1$, and all other full cliques are disjoint from that component. Removing another full clique lowers the bound again. Indeed one can always extend $r-1$ independent points outside that clique by a member of it. Thus outside any other full clique in the original graph the bound is at most $r-1$ too, proving isolation of all full cliques.

If the preceding case never occurs, each removal decreases $m$ by at least one so that $m\le h$ persists. We reach $h=2$, with $r-2$ full cliques removed in order. On the $2r+1$ surviving points there is an independent triple $Y$. Otherwise the graph of missing pairs is triangle-free and has maximum degree at most $r$, since every neighborhood is a clique in $G$. But
$$
 W\ \ge\ (r-1)(r+2)>(2r+1)r/2 .
$$
Each member of $Y$ has at most one neighbor among all the removed pivots, since it still sees at least one of the last two. Among the $r-3\ge4$ removed pivots other than the first, one therefore avoids $Y$. Choose it and then choose one point in each remaining removed clique except the first, extending the independent set greedily. Before each choice there are at most $r-1$ chosen points. The resulting $r$ independent points can be extended into the first clique, because the chosen later pivot has no neighbor there. This is impossible.

Finally $F$ must meet each isolated component, since it is a maximum independent set in $G$, and meets it just once. Deleting these components proves the claim. The single row and two-row cases give contradictions immediately, so $3\le k<r$.

