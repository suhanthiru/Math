# A local bound on the number of edges needed to reduce independence

**Research draft, 15 December 2026.** This extends [the criterion using arrivals](arrival.md) for the case with added edges. It accounts for all added edges inside the parts once. For an added edge between parts it charges at most half to each part. The result uses [the cubic bound](curved.md) and its arithmetic checks.

Fix $r\ge24$, and write $\rho=1/r$, $G=1-\rho$. Measure vertex counts in units of $r$ and unordered pair counts in units of $r^2$. Write $\mu(U)=|U|/r$. Let $J_0$ be a graph on $(h+z)r$ points, with $h\ge1$ an integer and $z\ge0$. Assume for every subset $U$ the missing mass in $J_0$ satisfies
$$
                       W_0(U)\ge G(\mu(U)-1).
$$
This holds in a single color of a hypothetical balanced coloring. Add edge mass $E$ to obtain $J$ of independence number at most $h$. Define
$$
              D=e(J)/r^2-Gh/2-(1-\rho/2)z
$$
using the **number** of edges $e(J)$ before normalization.

**Claim.** If $D\le 0.064$ then $E\ge Gz$. In case of equality the graph $J$ can be partitioned into $h$ cliques. In particular, on $hr+s$ vertices at least $(r-1)s$ added edges are necessary under the stated hypotheses.

## Bounding the cost of a partition

Assume $E\le Gz$. In any partition into $h$ parts of masses $1+\delta_i$, with missing mass $M$ inside parts and edge mass $Z$ across parts in $J$, we have
$$
       Z+\tfrac12\sum_i\delta_i^2=D+M,\qquad
       G\sum_i(\delta_i)_+\le M+E .
$$
The second follows from the hypothesis on $J_0$. Thus $\sum(-\delta_i)_+\le M/G$. In every partition of cost $M\le D$ each part has mass at least $q=1-D/G$. This permits the [cubic estimate](curved.md), with $D/q^2<0.0735$. Choose a partition minimizing $M$ in $J$. Then
$$
 M\le0.064(0.105+0.825\cdot0.0735+11\cdot0.0735^2)<0.0145,
 \qquad Z+\tfrac12\sum_i\delta_i^2<0.0785.                   \tag{1}
$$

## Counting the added edges

Let $B_i$ be the parts and $E_i$ the mass of added edges with exactly one endpoint in $B_i$. Set
$$
                F_i=W_0(B_i)-G\delta_i+E_i/2 .
$$
Thus $F_i\ge0$ and $\sum_i F_i=M+E-Gz\le M$. At a vertex $y\notin B_i$, let $n_i(y)$ count by mass the neighbors in $B_i$ **after** the additions. Fix $\sigma=0.226$ and write
$$
             \gamma_i=\rho+F_i/(2\sigma)<0.074,\qquad
             c_i(y)=n_i(y)-\delta_i-\gamma_i .
$$
Give $y$ credit $c_i(y)$ from this part if $c_i(y)>\sigma$, zero otherwise. We claim
$$
              F_i\ge \tfrac12 \int_{c_i(y)>\sigma} c_i(y).
                                                               \tag{2}
$$
Integrals are sums with measure $\rho$ per vertex.

For the proof take independent arrivals in $B_i$, one trial for each outside point with probability $t_y\in[0,1/2]$. Put $s=\int t_y$. Apply the assumed lower bound on $W_0$ to the enlarged part and take expectations. The expected missing mass among arrivals is at most $s^2/2$. The expected missing mass between arrivals and the part is at most $\int t_y(1+\delta_i-n_i(y))+E_i/2$, since the discrepancy due to each added crossing edge has probability at most $1/2$. Rearranging gives
$$
                 F_i\ge\int t_y(n_i(y)-\delta_i-\rho)-s^2/2.     \tag{3}
$$
On the credited set one can attain any $s$ between zero and half its mass. If $F_i>0$ and half that mass is at least $F_i/\sigma$, take $s=F_i/\sigma=2(\gamma_i-\rho)$. Then (3) gives $F_i>s\sigma=F_i$. For $F_i=0$ the credited set must be empty by taking any sufficiently small positive $s$ if possible. Otherwise take probability $1/2$ throughout the credited set. Since $s\le2(\gamma_i-\rho)$, (3) gives (2).

## Completing an independent set

Let $C(y)$ be the sum of all credits at $y$. On the set of points still present, let $A(y)$ be the mass of current nonneighbors of $y$ in its own part in $J$, excluding itself. Repeatedly remove any point with $C(y)/2>A(y)$, paying for its remaining internal missing pairs. Points with no such pairs may also be set aside. Nothing is removed from the actual graph or from the partition. If all pairs are paid and $M>0$, at least one inequality is strict and (2) gives
$$
                       M<\tfrac12\int C\le\sum_i F_i\le M .
$$

Otherwise let $b>0$ be the maximum $A(y)$ at termination. Every remaining $y$ satisfies $C(y)\le 2A(y)\le2b$.

* If $b\le\sigma/2$, prescribe any remaining internal missing pair. Both have zero credit. For any other part $j$ the mass avoiding their combined neighborhoods is at least
$$
                 1-\delta_j-2\gamma_j-2\sigma>0.4-\delta_j>0 .
$$
The final inequality follows from (1). For two distinct other parts, with deviations $a,c$, the product of their available masses exceeds $Z$, since
$$
         (0.4-a)(0.4-c)+\tfrac12(a^2+c^2)
                =0.08+\tfrac12(a+c-0.4)^2>0.0785 .
$$
Use one uniformly random available member of each other part, independently. The expected number of edges among the choices is below one, so a conflict-free choice exists. This also holds directly with fewer than two other parts. Together with the pair there are $h+1$ independent vertices.
* If $b>\sigma/2$, prescribe one point attaining $b$ and use its remaining internal nonneighbors as the list in its own part. In every other part the list of nonneighbors has mass at least $b$ by minimality of $M$ under moving this point. Its mass is also at least $1-\gamma_j-2b>0.926-2b$ by the credit bound. Thus every two lists have product at least
$$
       b\max(b,0.926-2b)
          \ge\min\{0.113\cdot0.700,(0.926/3)^2\}>0.0785 .
$$
Indeed the product is concave up to $0.926/3$ and increasing thereafter. The same sampling argument gives $h$ independent representatives avoiding the prescribed point, again impossible.

This proves $M=0$. The sum of $F_i$ now forces $E\ge Gz$, as asserted.

## A condition using only the order and number of additions

For an induced subgraph of one color, complementary Turán in all other colors gives
$$
          D\le \rho\binom h2-(1-h\rho)z+z^2/2+E .
$$
In particular the strict inequality $E<Gz$ is impossible whenever
$$
                  \rho\binom h2+(h-1)\rho z+z^2/2\le0.064.
$$
The hypothesis on the density matters. This lemma alone does not cover the whole range of parameters in the coloring problem.
