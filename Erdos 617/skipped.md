# Colors missed at a set and simultaneous obstructions at light pivots

**Research draft, 16 December 2026.** These are further tests for the [finite argument](finite-proof.md). Write $r=w+1$ for the number of colors. All adjacency, degrees, cliques and independent sets without a color specified use a selected color $G$. Write $W(B)$ for the number of pairs missing from $G$ in $B$. In particular
$$
                         W(B)\ge w(|B|-r).
$$
Write $T(a,b)$ for the minimum number of edges on $a$ vertices with independence number at most $b$, and $B(t)=\binom{t}{2}$.

## Counting colors that fail to reach a set

Let $U$ have size $r$, and $Y$ consist of $k$ points outside $U$ sending at least $r$ edges into $U$ in total. This applies, for example, when $Y$ is an independent $k$-set in a graph containing $U$ of independence number at most $k$. If $k<r$ then
$$
                      T(r-k,W(U))\le B(k).                   \tag{1}
$$
To prove this, for each alternative color $i$ let $m_i$ be the number of its edges in $U$, and let $Y_i$ be the set of points in $Y$ with no neighbor of color $i$ in $U$. A point sending $b$ edges of $G$ into $U$ has at most $r-b$ other colors on the cut. Hence $\sum_i |Y_i|\ge r-k$. In color $i$ the set $U$ contains at least $r-m_i$ independent points by deleting endpoints of edges. Consequently $Y_i$ has independence number at most $m_i$ in this color and is empty when $m_i=0$. Thus $W(U)\ge1$. Summing $T(|Y_i|,m_i)$ over positive $m_i$ counts at most $B(k)$ edges. The sum is at least $T(r-k,W(U))$ by balancing all the parts together. This proves (1).

For an additional test, consider two positive counts $m_i,m_j$. Color pairs in $Y_i\cap Y_j$ according to whether they have color $i$ or not. In the first category a clique of order $m_j+1$ is impossible and in the second a clique of order $m_i+1$ is impossible. The elementary Ramsey bound obtained by Pascal's recurrence therefore gives
$$
 |Y_i\cap Y_j|\le \binom{m_i+m_j}{m_i}-1.
$$
Counting pairs of missed colors at each point of $Y$, then balancing those counts of missed colors among the $k$ points, gives
$$
 T(r-k,k)\le\sum_{i<j:\ m_i m_j>0}
                 \min\left(k,\binom{m_i+m_j}{m_i}-1\right).      \tag{2}
$$
It suffices to try integer partitions of $W(U)$ for the positive counts. One can stop using (2) above any desired bound to save time. For instance if $r=25,\ k=6$, already $T(19,7)=17>15$ gives $W(U)\ge8$.

## A short list of at most three

Consider independent pivots with the private cliques of the finite argument. A light pivot has a private clique of order $w$. Suppose two nonadjacent points $y,z$ outside two such cliques $C,D$ leave lists $A\subset C,\ B'\subset D$ of points avoiding both of them, with sizes $a,b$. If there is no independent choice from the lists, all the pairs between them are edges. Apply the missing-pair bound to $C\cup B'\cup\{y,z\}$. This set is missing at most
$$
                 b(w-a)+(w+a)+2b+1
$$
pairs. The first term concerns the cut, the second the pairs from $C$ to $y,z$, since at least $w-a$ of these contacts are present. The lower bound is $w(b+1)$. Interchanging the roles of the two cliques gives
$$
                  ab\le \min(a+2b,b+2a)+1.                  \tag{3}
$$
Thus if $a\le b$, either $a\le2$ or $a=b=3$. Indeed $(a-1)b\le2a+1$. No dependence on $r$ remains in this list bound.

## Charging several missing pairs

Suppose $w\ge19$, and every $r$-set of the ambient graph has at least $W$ missing pairs. There are $\ell$ light cliques. Consider any collection of distinct missing pairs outside the light cliques such that each pair is blocked at one light clique, or at two as in (3). Being blocked at one means its avoiding list is empty. If $W\ge9$ there are at most $\ell$ pairs. If $W\ge8$ there are at most $\lfloor3\ell/2\rfloor$.

Give unit weight to a single target with list size at most two when available. Otherwise give half to each of the two targets with lists of size three. At a fixed target $C$ put $n(y)=|N(y)\cap C|$. Any point outside $C$ has $n(y)\le w-W$, and for any set $X$ of such points,
$$
                    \sum_{y\in X}n(y)\le w+W(X)
$$
by applying the bound to $C\cup X$. A pair receiving weight at $C$ has sum of contacts at least $w-a$, where $a\le3$. Two disjoint pairs are impossible since $2(w-3)>w+6$. Three pairs forming a triangle are impossible since $3(w-3)>2(w+3)$. Thus all pairs at the target share a center. For any $t$ of them with list sizes $a_1,\ldots,a_t$, counting that center $t-1$ extra times gives
$$
                   (t-1)W\le \sum a_i+B(t+1).
$$
In particular $t=3$ is impossible at $W\ge8$. For two pairs the list sizes sum to at least $W-3$. If $W\ge9$, they both have size three and carry half a unit each. If $W=8$, at least one has size three. This proves both assertions.

In particular, in any nonlight row take its private clique together with all its assigned doubles having a light partner. Every missing pair there is blocked in the stated way. Otherwise retain all unaffected pivots and use the available representatives at the one or two affected light pivots to extend the pair past the independence bound. This reasoning applies simultaneously to all those nonlight rows. When the bound on the total is less than $W$, none of the enlarged rows can reach order $r$.

For a double assigned at a nonlight row, with a light partner, write $p,q$ for the miss counts in that order. If $p>0$, a missed point in the first clique sees all $q$ missed points of the second one. Hence $q\le w-W$ by the bound on $r$-sets.

## When at most two pairs are missing

The two-edge case also gives an order reduction. Let $r>2k$, and let $H$ be a selected color graph on $n$ vertices with independence number at most $k$, minimum degree $s-1$ and edge limit $M$. Suppose that for every $r$-set $U\subset V(H)$ an independent $k$-set exists outside $U$.

If $W(U)=2$, there is a single point $y$ contained in **every** such independent set outside this $U$. Indeed any independent $k$-set outside dominates $U$, and so at least one vertex of it sends three or more edges to $U$ since $2k<r$. That point misses at least two of the other colors on the cut. Each missed color must occur inside $U$ by the independence bound $r$ in that other color. Hence the two missing pairs have distinct colors, say $i,j$, and the point sees exactly three edges of the selected color in $U$. All outside vertices with three such edges must skip both $i,j$. Two distinct such vertices would have to be adjacent in color $i$, since one can take $r-1$ independent vertices in $U$ in that color. The same would hold in color $j$, impossible.

Deleting $U$ and this unique $y$ leaves independence number at most $k-1$. The number of removed edges is at least
$$
       (r+1)(s-1)-[B(r)-2+3]=(r+1)(s-1)-B(r)-1 .
$$
Thus if this quantity plus the available edge floor at index $k-1$ and order $n-r-1$ exceeds $M$, then $W(U)=2$ is impossible. Smaller counts were already excluded since every independent $k$-set outside requires a point missing two other colors. In particular at $n=kr+1,\ s=r+2$ the deletion costs at least $B(r)+3r$. With the floor $(k-1)B(r)+B(r+1)-3r+4$ this exceeds the main edge budget by four.

The first hypothesis on $U$ matters. The finite program invokes this step only when that exterior independence condition is supplied by an earlier bound.

