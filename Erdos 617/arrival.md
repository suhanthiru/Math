# A partition criterion from weighted arrivals

**Research draft, 15 December 2026.** The integer part of the proof is [arrivals.py](arrivals.py). The terminology of rows and arrivals comes from the [9,825 cutoff proof](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff-9825/Argument.md). Here copies in different target rows have probabilities with **sum of squares** at most one. The reason is that an internal pair of missing endpoints is counted twice if both endpoints supply payments. This pays for a collision when they both arrive in the same target row. The proof does not use the reported uniform cutoff.

## Criterion

Take $r\ge30$, $h\ge3$. Write $\rho=1/r$ and measure vertices in units of $r$ and unordered pairs in units of $r^2$. Suppose a graph $G$ on $(h+z)r$ vertices with $z\ge0$ has independence number at most $h$ and, for every set $V$, at least $(r-1)(|V|-r)$ missing pairs on $V$. Define
$$
 D=\frac{e(G)}{r^2}-\frac{1-\rho}{2}h-(1-\rho/2)z .
$$
If $D\le1/10$, then $z=0$ and $G$ partitions into $h$ cliques of size $r$.

**Application to Erdős 617.** In a hypothetical balanced coloring, take an induced graph of one color on $hr$ vertices, with independence number at most $h$. Each of the other $r-1$ colors has at least $r\binom h2$ edges on the vertices by Turán. Hence $D\le h(h-1)/(2r)$. The missing-pair condition follows by deleting one endpoint of each edge in each other color in turn, using that its independence number is at most $r$. Consequently if
$$
                            r\ge5h(h-1),
$$
the graph must have the indicated clique partition. On $hr+1$ vertices independence at most $h$ is then impossible. The last point outside the partition, and any previously chosen representatives from different cliques, each forbid at most one point per remaining clique by the missing-pair condition. Since $h<r$, choose one from each to get $h+1$ independent points.

In particular, a minimal index $k$ from [the finite reduction](finite-proof.md) has $5k(k-1)>r$ when $r\ge30$, since the two-pivot case is already excluded. The unrestricted range is still open in this argument.

## Choosing the partition

Take a partition of the vertices into $h$ rows $B_i$, initially allowing empty rows, minimizing the mass $M$ of all missing pairs internal to rows. Write $M_i$ for the cost of row $i$, $1+\delta_i$ for its mass and $Z$ for the mass of edges across rows. Counting edges gives
$$
                Z=D+M-\frac12\sum_i\delta_i^2 .
$$
Also $M\le D$. Indeed, in a different partition obtained by successively deleting minimum-degree closed neighborhoods, each missing pair costs at least two edges to later parts, counting at the two endpoints by minimum degree. There are at most $h$ parts, because the chosen centers are independent. Pad with empty parts and use the same identity there. This is the minimum-degree argument for [Füredi's stability theorem](https://arxiv.org/abs/1501.03129).

Write $\mu$ for vertex mass and $W$ for unordered missing-pair mass. Thus $W(V)\ge(1-\rho)(\mu(V)-1)$. It follows that
$$
 \sum_i(\delta_i)_+\le M/(1-\rho)\le 3/29,\qquad
 \sum_i(-\delta_i)_+\le 3/29
$$
by $z\ge0$. In particular all rows are nonempty. Work with upper bounds $U\ge Z,\ d\ge\max|\delta_i|$ given by either of the following two pairs:
$$
 (U,d)=(0.2000,0.0800),\qquad (U,d)=(0.1968,0.1035).
$$
Use the first when all deviations are at most $0.08$ in absolute value. Otherwise one square in the identity for $Z$ is at least $0.08^2$, giving the second pair.

## Terms available at one vertex

For $x$ in row $i$ let $A_x$ be the mass of its nonneighbors in its own row, excluding $x$. For $j\ne i$ let $n_j(x)$ be the mass of its neighbors in $B_j$ and $a_j(x)=1+\delta_j-n_j(x)$. Moving the vertex cannot improve the partition, so $a_j(x)\ge A_x$.

Let $R_i$ count the mass of crossing edges between rows other than $i$. Call $x$ marked if $A_x>0$ and there are probabilities $t_j(x)\in[0,1]$ with $\sum_{j\ne i}t_j(x)^2\le1$ and
$$
 \sum_{j\ne i}\left[t_j(x)(n_j(x)-\delta_j-\rho)
          -\frac{t_j(x)^2 R_i}{2 n_j(x)}\right] > A_x . \tag{1}
$$
Use $t_j=0$ at zero denominators and interpret the term as zero. The scalar argument below proves that **every missing pair within a row has a marked endpoint**.

Here is why this suffices. For every marked $x\in B_i$, send a copy to each $B_j$ independently with probability $t_j(x)$, keeping $x$ in $B_i$. Use independent randomness for different vertices too. All unmarked points have zero probabilities. Apply the lower bound on $W$ to each row enlarged by these arrivals. Subtracting the missing pairs from arrivals to original row members and between two arrivals and taking expectations yields
$$
 M\ge (1-\rho)z+
       \rho\sum_{i,x\in B_i}\sum_{j\ne i}t_j(x)(n_j(x)-\delta_j-\rho)
       -\mathcal L ,
$$
where the outer sum runs over every original vertex once, and $\mathcal L$ is the expected mass of nonadjacent arrival pairs summed over targets.

For arrivals from distinct original rows aiming at the same target $j$, bound a pair's probability by
$$
 t_j(x)t_j(y)\le\frac12
 \left(\frac{t_j(x)^2n_j(y)}{n_j(x)}
       +\frac{t_j(y)^2n_j(x)}{n_j(y)}\right).
$$
Only pairs with positive probabilities are needed. For a fixed $x\in B_i$, the sum of $\rho n_j(y)$ over points $y$ outside $B_i,B_j$ is at most $R_i$. This bounds the loss from such pairs by the quadratic terms in (1) summed with factor $\rho$.

For each missing pair with both endpoints marked in the **same** original row, the sum over targets of the simultaneous arrival probabilities is at most one by Cauchy–Schwarz. Such a pair already contributes twice to $\rho\sum_{x\text{ marked}} A_x$, while every other internal missing pair contributes once. Thus this second loss is paid by the second copy of those terms. If any vertex is marked, (1) now gives $M>(1-\rho)z+M$, impossible. Hence no internal pairs are missing, and the missing-pair condition together with $z\ge0$ proves the criterion.

## Selecting the targets

Fix $x\in B_i$ with $A=A_x>0$, and put $R=R_i$. Use the two smallest adjusted list masses outside its row
$$
 b\le c,\qquad
 \text{where each adjusted mass is } a_j(x)-(\delta_j+d)/3.
$$
They lie in $[-2d/3,1+d/3]$. We will prove that $x$ is marked whenever
$$
               (2b-1+d/3)_+(2c-1+d/3)_+\le R . \tag{2}
$$
Indeed, suppose an internal missing pair $x,y$ had both endpoints failing (2). For the list of points in each other row avoiding both, its mass is at least $a_j(x)+a_j(y)-1-\delta_j$. This is at least the average of $2b_j(x)-1+d/3$ and $2b_j(y)-1+d/3$, where $b_j$ denotes the adjusted mass. These expressions are positive since both endpoints fail (2). In any two different rows the product of the two list masses is greater than $R$, by applying arithmetic-geometric mean at each row. Choosing uniformly and independently from the lists has expected edge count below one, so independent representatives exist. Together with $x,y$ these contradict the independence bound.

## The scalar verification

First choose representatives from the nonneighbors of $x$ in all rows including its own. They cannot be independent, so the product of the two shortest list masses is at most $Z$ by the same expectation argument. By minimality the shortest mass can be taken to be $A$. Thus $A\le\sqrt U$ and $A\le b+2d/3$. If $b>0$, the lists outside row $i$ have smallest and second smallest actual masses at least $b,c$, respectively, whether or not the adjustment changed their order. Counting crossing edges incident and nonincident to $B_i$ separately gives
$$
        1\le\frac{U-R}{A b}+\frac{R}{bc}.
$$
If $bc>U$, this gives
$$
                     A\le\frac{(U-R)c}{bc-R}. \tag{3}
$$
The bound decreases with $b,c,R$ there. In the same expectation argument one may always replace $b$ by $A$. If $c>\sqrt U$ use the fact that the second outside list still has size at least $c$, to give
$$
                     A^2\le U-R+RA/c. \tag{4}
$$
The positive upper root decreases with $c,R$, since $A\le\sqrt U<c$ and the root itself is at most $\sqrt U$.

For a row with adjusted list mass $y$ and deviation $\delta$, its contact mass is $n=1-y+(2\delta-d)/3$. Given $t\in[0,1]$, its term on the left of (1) is bounded below by
$$
 t(1-y-(\delta+d)/3-1/30)-\frac{t^2R}{2(1-y+(2\delta-d)/3)} .
$$
For $1-y-d>0$ this is concave in $\delta$ and nonincreasing in $y,R$. Evaluate at $\delta=\pm d$ and take the smaller value. Otherwise allow only $t=0$ in the lower bound. Use the two target rows of adjusted masses $b,c$, assigning them probabilities $i/12,j/12$ with $0\le i,j\le12$ and $i^2+j^2\le144$. Other probabilities are zero.

The accompanying program checks that these choices suffice throughout (2). Its starting closed box is the full pair of adjusted-mass intervals and $0\le R\le U$. Each box is processed as follows.

1. Intersect the coordinate bounds with $b\le c$, increasing the lower bound on $R$ from (2). Empty boxes need no check.
2. Use the upper bounds on $A$ just obtained, applying (3) and (4) when their strict conditions hold at the lower endpoints. In (4) the root is bounded with an upward rounding of $R/c$ at those endpoints.
3. Take the upper endpoints of $b,c,R$ for the two gains, always allowing the zero choice. If some allowable gains sum to **strictly** more than the upper bound on $A$, the entire box passes. Otherwise split a coordinate in half with both children containing the common midpoint. Failure to certify at the minimum width raises an exception.

The scaling factor is $60{,}000$. It is used for interval endpoints and inequalities with outward rounding, without restricting the real variables to a grid. Running `python -B arrivals.py` gives 2,511 nonempty certified terminal boxes in the first case and 6,535 in the second. The argument needs no estimate of the number of rows in the partition.

## Allowing added edges

In the criterion suppose the missing-pair condition holds before adding some edges of total mass $E$. Use the graph **after** the additions for $\alpha$, $D$, and the minimum partition. If $D+E\le1/10$ and $2E\le(1-\rho)z$, the same conclusion holds. In fact the case $z>0$ is impossible.

To see this, the deviation bounds use only $\sum(\delta_i)_+\le(M+E)/(1-\rho)$. The choices of $U,d$ are still valid. When using the enlarged rows, the total penalty on the right due to added edges is at most $2E$ in expectation. For each vertex form a vector of its inclusion probabilities in all enlarged rows. It has one entry equal to one for its original row and sum of squares at most two including its arrival probabilities. Each added edge is counted in expectation the inner product of two such vectors, at most two. Thus if any mark occurs the proof gives $M>M+(1-\rho)z-2E$. Without marks we have $M=0$ and $(1-\rho)z\le E$ using the original disjoint partition.

For a selected color on $(h+z)r$ points of a hypothetical balanced coloring, with $0<z\le1$, the usual Turán bounds in the other colors give, before the additions,
$$
                 D\le \rho\binom h2-(1-h\rho)z+z^2/2 .
$$
For the robust conclusion it suffices that this expression plus $2E$ is at most $1/10$ and $2E\le(1-\rho)z$. In particular take $h\ge3,\ r\ge5h(h-1)$. Then $h\rho\le1/10$, so **any** added mass $E\le z/5$ is allowed throughout $0<z\le1$, and $E\le z/3$ suffices for $0<z\le2/5$.


