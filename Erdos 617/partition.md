# A product estimate for a partition of a graph with bounded independence number

**Research draft, 15 December 2026.** All masses are measured in units of $r$ vertices or $r^2$ edges. Missing pairs are counted unordered. There is no coloring assumption in the first lemma. The argument was motivated by [the two-price calculation for 9,825](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff-9825/Argument.md).

## Partition lemma

Let $J$ be a graph with independence number at most $h$, and minimize the number of internal missing pairs over partitions into $h$ parts, allowing empty parts. Let $M$ be the resulting mass of missing pairs inside parts, $Z$ the mass of edges between parts and $q>0$ a lower bound on the mass of each part. If $z=\sqrt{Z}<q$, then
$$
 M\le Z\,\frac{z}{q-z}. \tag{1}
$$
For $h=1$ the graph is complete and the result is immediate. Assume $h\ge2$.

For a point $x$ let $A_x$ be the mass of the other vertices in its part nonadjacent to it, and $u_x$ the mass of neighbors in all other parts together. Moving $x$ into any other part shows its mass of nonneighbors there is at least $A_x$. If $A_x>0$, take the lists of nonneighbors in the $h$ parts, excluding $x$. Representatives from these lists cannot be independent, since they would extend $x$. By choosing independently and uniformly, the product of the two shortest list masses is at most $Z$. In particular $A_x\le z$, and if $z=0$ this already proves (1).

From now until the final summation, divide vertex masses by $z$, and edge masses by $z^2$. Thus the total crossing edge mass is one. Put $Q=q/z>1$.

## Two tests at a missing pair

Take a nonedge $xy$ within part $i$. Write $A=A_x/z,\ B=A_y/z,\ u=u_x/z,\ v=u_y/z$, so $0<A,B\le1$. We prove
$$
                 \frac uA+\frac vB\ \ge\ 2(Q-1). \tag{2}
$$

For an individual point $x$ the two shortest nonneighbor lists have masses $A$ and $t\ge A$, where $t$ is the smallest list mass outside part $i$. Thus $A(Q-u)\le At\le1$. There is a corresponding bound for $y$. If $u\ge1$ this gives $u/A\ge Q-1$, using $u(Q-u)\ge Q-1$ for $1\le u\le Q-1$ and $A\le1$ otherwise. The same argument applies for $v\ge1$. In fact $u/A\ge Q-1$ whenever $u\ge c=\min(1,Q-1)$, and likewise for $v$. Thus by interchanging the points if needed assume $0\le v<c$.

Write $s\ge t$ for the second smallest list mass outside part $i$, using the lists for $x$. We have $s+t\ge2Q-u$. We claim
$$
                      (t-v)s\le1-Av . \tag{3}
$$
This is immediate when $t\le v$. If $h=2$ we must have $t\le v$, because no point of the other part can avoid both $x,y$. In that case take any $s\ge t$ also satisfying $s+t\ge2Q-u$.

Suppose then $t>v$ and $h\ge3$. Let $e$ be the crossing edge mass between parts other than $i$. Choose one point independently and uniformly from each nonneighbor list of $x$. At least one edge must occur among the representatives, so
$$
                   1\le\frac{1-e}{At}+\frac{e}{ts}.
$$
Now take just the lists outside $i$ and remove all neighbors of $y$. This removes total mass at most $v$, so the product of any two remaining list masses is at least $(t-v)s$. Indeed, for initial masses $b\le c$, the product after removal is at least $(b-v)c$ by assigning all the loss to the smaller list. Independent representatives would extend $x,y$, hence $e\ge(t-v)s$. Combining gives $At+(t-v)(s-A)\le1$, proving (3).

For $t\ge v$, the function
$$
             (t-v)\max(t,2Q-u-t)
$$
is nondecreasing in $t$. Since $t\ge A$ and $t\ge Q-u$, substituting either lower bound, whenever it exceeds $v$, gives
$$
  u\ge Q-v-\frac{1-Av}{Q},\qquad
  u\ge 2Q-A-\frac{1-Av}{A-v}\quad (v<A). \tag{4}
$$
The first bound also holds if $Q-u\le v$.

## Scalar verification

Use $v/B\ge v(Q-v)$. For each of the two lower bounds $U$ in (4), the function $U/A+v(Q-v)$ is concave in $v$ on its domain. For the second one use $(1-Av)/(A-v)=A+(1-A^2)/(A-v)$.

At $v=c$ the first expression $U/A+v(Q-v)$ is at least $2(Q-1)$. Indeed $v(Q-v)=Q-1$ and $U/A=(Q-c-1/Q)/A+c/Q\ge Q-1$, since $c\le Q-1$ and $c\le1$. When $A\le1/Q$, use the first expression throughout $[0,c]$. At $v=0$ it is at least $Q^2-1\ge2(Q-1)$.

When $A>1/Q$, put $v_0=(QA-1)/(Q-A)\in(0,A]$. Use the second bound from zero to $v_0$ and, if $v_0<c$, the first from $v_0$ to $c$. At zero the excess over $2(Q-1)$ is $(1/A-1)(2Q-1-1/A)\ge0$. The value needed at $c$ for the first bound was checked above. At $v_0$ both bounds give $u\ge Q-A$. If $A=1$ the second formula extends continuously to $v=1$ with value $2Q-2\ge Q-A$. At this endpoint the desired inequality reduces to
$$
 \frac{Q}{A}-1+v_0(Q-v_0)\ge2(Q-1).
$$
Substitute $A=(1+Qv_0)/(Q+v_0)$. The difference between the two sides becomes
$$
 \frac{1-v_0}{1+Qv_0}\big[Q(Q-1)-(Q-1-v_0)(1+Qv_0)\big].
$$
For $1<Q\le2$ the bracket is $(Q-1)^2(1-v_0)+(2-Q)v_0+Qv_0^2\ge0$. For $Q\ge2$, writing $t'=1-v_0$ makes the bracket $2+(Q^2-3Q-1)t'+Q(t')^2\ge2-3t'+2(t')^2>0$. This proves (2).

In the original units sum (2) over all internal missing pairs. Each vertex with $A_x>0$ contributes $r A_x\cdot u_x/A_x$. The sum is at most $2r^2 Z$, so $2(Q-1)M\le2Z$, as claimed.

