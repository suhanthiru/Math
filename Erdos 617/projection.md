# Counting incidences with full cliques across all colors

**Research notes, 16 December 2026.** These necessary conditions for Erdős 617 use all color classes simultaneously. In particular they limit how often a pair of nonneighbors with very similar neighborhoods can involve a vertex of small degree in one color.

Suppose the coloring exists for $r\ge26$, put $N=r^2+1$, and discard redundant edges in each color as in [the pivot reduction](peeling.md). In each color $i$ choose a largest packing of disjoint cliques of order $r$. Call the chosen cliques lines, let $q_i$ count them, and let $V_i$ be their union. They need not be isolated. Put
$$
 Q=\sum_i q_i,\quad t_x=|\{i:x\in V_i\}|,\qquad \mu=rQ/N.
$$

## Moments

We have
$$
 Q\ge r^2-\frac{r(r^2-3r+7)}{2r-5}\ge N/2,\qquad
 \mu\ge r/2 .
$$
Indeed, (1) of [the isolation note](isolation.md) gives the first bound on summing, since the sum of $2e_i-r^2(r-1)$ over the colors is at most $r^2(r+1)$. The second follows by expansion. Since lines of different colors meet at most once,
$$
 \sum_x t_x=rQ,\qquad
 \sum_x t_x^2\le rQ+Q^2-\sum_i q_i^2 .
$$
For $g_x=1-t_x/\mu$ this implies
$$
 \sum_x g_x^2\le N(1/\mu-1/r+1/r^2-1/r^3)
             \le (1+1/r+1/r^2+1/r^3)r\le 1.041r .             \tag{1}
$$
Here we used $\sum_i q_i^2\ge Q^2/r$. In particular if $Z=\{x:t_x\le r/10\}$, we have $g_x\ge0.8$ on $Z$ and $|Z|\le1.041r/0.64$.

## Pointwise degree budget

Write $N_i[x]$ for the closed neighborhood and $d_i(x)$ for the ordinary degree of $x$ in color $i$. Every line of another color is an independent $r$-set in $i$ and so meets $N_i[x]$. Hence
$$
 D_i(x)=\sum_{y\in N_i[x]}(t_y-\mathbf 1_{V_i}(y))-(Q-q_i)\ge0.
$$
For $y\ne x$ an edge $xy$ is used by at most one color. In summing the deductions $\mathbf 1_{V_i}(y)$ over all closed neighborhoods of $x$, each line containing $x$ contributes its $r$ members. Thus
$$
 \sum_i D_i(x)\le rQ+(r-1)t_x-rt_x-(r-1)Q=Q-t_x.               \tag{2}
$$
If $x\notin V_i$ then at most $q_i$ members of $N_i[x]$ are in $V_i$, by the bound of one contact with a full clique from outside. For any family of $h$ such colors, let $U$ be the union of the **open** neighborhoods of $x$ in these colors. Adding their inequalities in (2) gives
$$
 |U|=\sum_i d_i(x),\qquad
 \sum_{y\in U}t_y\le (h+1)(Q-t_x),
$$
where the degree sum is over the family. Thus for **any** $c\ge0$, with $u=|U|/r$ and $z=|Z|/r$,
$$
 u-(h+1)(1+1/r^2)+0.8cz
 \le \sqrt{1.041\big(u+(2c+c^2)z\big)} .                       \tag{3}
$$
This follows by applying Cauchy–Schwarz and (1) to $\sum_y g_y(\mathbf 1_U(y)+c\mathbf 1_Z(y))$ and using $|U\cap Z|\le |Z|$.

## A bound of five per color on average

Call an incidence $(x,i)$ exceptional if
$$
            x\notin V_i,\quad t_x\le r/10,\quad
            d_i(x)+1\ge 1.9r .
$$
There are **fewer than $5r$ exceptional incidences**.

First, for any point, even without the restriction on $t_x$, at most four colors can satisfy the other two conditions. Otherwise use five in (3), with $c=0$. We would have $u\ge5(1.9-1/26)>9.30$, and $u-6.01\le\sqrt{1.041u}$, impossible already at $9.30$ and thereafter by squaring.

If $z<1.25$, then four per point of $Z$ suffice for the claim. Otherwise even four qualifying colors at any point are impossible. Indeed in (3) take $h=4,c=2$. Then $u\ge4(1.9-1/26)>7.44$ and
$$
             (u-5.01+1.6z)^2\le 1.041(u+8z).
$$
This fails at $(u,z)=(7.44,1.25)$ and the difference of the two sides is strictly increasing in each variable thereafter. Thus the number of exceptional incidences is at most $3|Z|\le 3(1.041/0.64)r<5r$.

## Nonadjacent vertices

Let $x,y$ be nonadjacent in color $i$. Each chosen line through $y$ other than one of color $i$ contains a point of $N_i[x]$. No such point lies in $N_i[y]$, as each such line is independent in $i$ and $y\notin N_i[x]$. Distinct lines through $y$ have no other point in common. Consequently
$$
              t_y-\mathbf 1_{V_i}(y)\le |N_i[x]\setminus N_i[y]| . \tag{4}
$$
For example, suppose $H$ is an induced subgraph of color $i$ with the property that for nonadjacent pairs in $H$ the union of their closed neighborhoods in $H$ has order at least $2r+1$. This holds for a minimal graph as in [the finite argument](finite-proof.md), by removing the two neighborhoods and using the order bound at index $k-2$. If
$$
 x,y\in H,\quad x\not\sim_i y,\quad y\notin V_i,\quad
 |N_i[x]\setminus N_i[y]|\le r/10 ,
$$
then $(y,i)$ is exceptional. Indeed (4) gives the line bound, and the neighborhood union in $H$ forces $|N_i[y]|\ge 2r+1-r/10$. The small difference in the hypothesis concerns the **ambient** graph. If $H$ is the whole residual graph left after removing isolated full components, these ambient neighborhoods equal the residual neighborhoods.

This argument counts incidences, so several witnesses $x$ for the same $(y,i)$ contribute only once. It does not by itself force any such incidence to occur.

