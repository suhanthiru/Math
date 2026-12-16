# Degree and replacement tests for finite orders

**Research draft, 15 December 2026.** These tests supplement [the finite proof](finite-proof.md). The first one uses degree information from each of the other colors. The second uses the [random replacement method](completion.md) in the setting of minimum-degree-sum pivots. In this note all counts are unnormalized.

Let $J$ be an induced graph for the selected color on $kr+x$ vertices, $x=0$ or $1$, with independence number at most $k$. Suppose there is no clique of size $r$. Put $w=r-1$, $B(t)=\binom t2$, and write $T(n,k)$ for the balanced union of $k$ cliques edge count. Each other color has independence number at most $r$. Use $W(U)$ for the number of missing pairs of the selected color in $U$, so $W(U)\ge w T(|U|,r)$.

## Counting repeated colors

Suppose that outside every set $U$ of $r$ vertices of $J$ there are $k$ independent points. This is exactly the condition used to raise the missing-pair bound in Section 4 of [the finite proof](finite-proof.md). Then for every $1\le h\le k$, put
$$
                  b=h\lfloor r/k\rfloor+\min(h,r\bmod k).
$$
We have
$$
             W(U)\ge b-B(h+1)+\lceil(h^2-b)_+/3\rceil .       \tag{1}
$$
Here $z_+=\max(0,z)$.

To see this, consider any one of the other colors on $r+h$ vertices with $m$ edges. It has vertex cover number at least $h$. For its degrees $d_v$,
$$
                         \sum_v (d_v-1)_+\le3(m-h).
$$
Indeed the minimum vertex cover size is at most $\sum d_v/(d_v+1)$, by putting vertices earlier than all their neighbors in a random order into an independent set. For nonnegative integers $d$,
$3d/(d+1)\le 3d/2-(d-1)_+$, giving the bound.

Take $h$ members of the independent $k$-set with largest contact counts into $U$, and let their total contacts be $b'$. We have $b'\ge b$ since the $k$-set sees all of $U$. For a chosen member with $t$ contacts there are $r+h-1-t$ incident edges of the other colors in this union. The total excess of degrees over one in those colors at that point is at least $(h-t)_+$. Thus the other colors supply at least $wh+(h^2-b')_+/3$ edges together. They have exactly $W(U)+rh-b'+B(h)$ edges here. Rearranging and using monotonicity in $b'$ proves (1).

## Completing some of the pivots

Use an independent set of $k$ pivots with minimum total degree. The private clique $C_i$ consists of all vertices with support just $i$, including the pivot. Let the minimum degree of $J$ be $s-1$, and $v_i$ the degree of pivot $i$ above this minimum. Every member of $C_i$ has degree at least $s-1+v_i$, by replacing that pivot. Write $e'_q=d_J(q)-(s-1)-v_i$ for a member $q$ of this clique. It is nonnegative.

Select $\ell$ of the private cliques of order $w$, called light in this test, with $1\le\ell<k$. Put $h=k-\ell$. Let $Y$ be everything outside the selected cliques. Thus
$$
                    y=|Y|=hr+\ell+x .
$$
For each selected $i$ there are $f_i=s+v_i-w$ points of $Y$ seeing pivot $i$. They are its triggers. A member $q$ of $C_i$ has exactly $f_i+e'_q$ neighbors outside $C_i$. Let $H_0$ be the total support surplus, the sum over vertices with at least two supports of their support sizes less two.

Suppose each trigger vertex $a$ can be assigned a distribution of choices, one point in each selected clique it triggers. Each choice must avoid $a$, and the points for this vertex must be mutually nonadjacent. Choices for different vertices are independent. Suppose the sum of probabilities received by any individual member of any selected clique is at most $p\le 2$. We can then add at most
$$
               A=\sum_{\rm selected} f_i^2 +
                      p\sum_{\rm selected}\sum_{q\in C_i}e'_q             \tag{2}
$$
edges to $J[Y]$ to produce a graph of independence number at most $h$.

For the construction, join each trigger to all the neighbors in $Y$ of its representatives. Also join two triggers if any two of their representatives from different cliques are adjacent. In an independent set of the resulting graph keep each untriggered selected pivot and use one of the drawn representatives for each triggered pivot. All replacements work together and with the independent set, proving the bound on its size.

To count the expected cost, write $p_q$ for the sum of probabilities at member $q$. An edge from $q$ to $Y$ contributes at most $p_q$. An edge between different selected cliques, with endpoints $q,q'$, contributes at most $p_qp_{q'}$ by independence across distinct triggers. Since both marginal loads are at most two, $p_qp_{q'}\le p_q+p_{q'}$. Consequently the total expectation is at most
$$
         \sum_{\rm selected}\sum_{q\in C_i}p_q(f_i+e'_q)\le A,
$$
because $\sum_{q\in C_i}p_q=f_i$. Take a realization at most this expensive.

### Obtaining the probabilities

Let $W\ge3$ be a lower bound on every $W(U)$ for $|U|=r$. For any trigger at $i$, its list of nonneighbors in $C_i$ has size at least $W$. Order the $f_i$ triggers by increasing list size. The size in position $j$ is at least
$$
        Q_j=\max\left(W,\ w-\left\lfloor (w+B(j))/j\right\rfloor\right).
$$
Indeed, at most $w+B(j)$ edges go from any $j$ triggers into $C_i$, by applying the missing-pair bound to their union with $C_i$.

If this trigger sees $u$ selected pivots, sample uniformly from each of its lists, conditioning on mutual independence in the graph. Between lists of sizes $a,b$ there are at most $a+b$ edges. To see this, take the two cliques together with the trigger, and apply the missing-pair bound to the resulting $2w+1$ vertices. Therefore the failure probability in the unconditioned draw is at most $(u-1)(1/Q_j+(u-1)/W)$, by summing $1/a+1/b$ over the cuts. When this bound is below one, a single member of the list at $i$ has conditional probability at most
$$
             \frac{W}{Q_j W-(u-1)(W+(u-1)Q_j)} .             \tag{3}
$$
This uses the unconditional bound $1/Q_j$ on the numerator.

In maximizing the sum of these bounds over $j$, the sum of the following costs for possible $u$'s cannot exceed $H_0$.
* For $u=1$ take zero. For $u=2$ take one. A double on two light indices is impossible by the product inequality of the finite proof when both misses are at least three.
* For $u=3$ take one, raised to two when $W\ge6$. A triple whose three light lists have sizes at least six admits independent representatives, by [the three-list test](nineteen.md).
* For $u=4$ take two, raised to three when $100w\le19W^2$ by [the four-list test](four-lists.md).
* For $u\ge5$ take $u-2$.

These are lower bounds on actual support surplus at each trigger. The integer test maximizes the sum of (3), rounding each up in thousandths. It suffices to do this for the largest $f_i$ since one may append choices with $u=1$. A nonpositive denominator, or a bound above two, simply disables this test.

### The contradiction

We have $e(J[Y])\le U=B(y)-w T(y,r)$. The graph with added edges needs at least $T(y,h)$ edges. Moreover if it is covered by $h$ cliques, partition into them and apply the missing-pair bound to the original graph on each part. At least $w(y-hr)$ edges were added. Otherwise for $h\ge2$ we have the stronger lower bound $T(y,h)+\lfloor y/h\rfloor-1$ on the total edges by [Brouwer's theorem](https://ir.cwi.nl/pub/6791/6791D.pdf), since $y\ge2h+1$.

Consequently $A$ in (2) must be at least
$$
 \max\left(T(y,h)-U,\ \min\left(w(y-hr),T(y,h)+\lfloor y/h\rfloor-1-U\right)\right)
$$
for $h\ge2$. For $h=1$ replace the inner minimum by $w(y-hr)$. An upper bound on the sum of $e'_q$ in (2) is the remaining budget $E'$ from the finite calculation. If the trace of assignments is known, we may first subtract all row costs outside the selected cliques that use only above-baseline excess in those other cliques and on the visitors. In particular the ordinary non-transfer calculation of those row costs has exactly this property.

