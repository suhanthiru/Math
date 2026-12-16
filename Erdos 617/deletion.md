# Deleting a neighborhood and placing its vertices again

**Research draft, 15 December 2026.** This estimates the cost of partitioning a graph with bounded independence number. It refines the minimum-degree argument for [Füredi's stability theorem](https://arxiv.org/abs/1501.03129). The estimate has a separate [integer certificate](deletion.py). No coloring hypotheses are needed.

## Statement

Fix a unit $r>0$, write $\rho=1/r$, and measure vertex counts in units of $r$ and unordered pair counts in units of $r^2$. Let $J$ be a graph of independence number at most $h$. A partition into $h$ rows, allowing empty rows, has cost the mass of pairs missing inside the rows. Set
$$
 D_h(J)=e(J)/r^2-(1-\rho)h/2-(1-\rho/2)(|J|/r-h).
$$
In a partition with cost $M$, crossing edge mass $Z$, and row masses $1+\delta_i$, one has
$$
                  D_h(J)=Z-M+\tfrac12\sum_i\delta_i^2.
$$
The minimum cost is at most $D_h(J)$, which is nonnegative. Indeed, remove successive closed neighborhoods of minimum-degree vertices. There are at most $h$ such parts, since the centers are independent. Each vertex of a part sends at least as many edges to the remaining vertices as it has nonneighbors in its part, by the minimum-degree choice. Thus $Z\ge2M$ for this partition after adding any necessary empty rows.

Assume that in **every** partition of cost at most $D_h(J)$, each row has mass at least $q>0$. For every pair $(U,\theta)$ in the table in [deletion.py](deletion.py), divided by 1,000, the following implication holds:
$$
 D_h(J)\le U q^2\qquad\Longrightarrow\qquad
      \min M\le\theta D_h(J).
$$
For example, one entry uses $U=0.060$ and $\theta=0.265$.

## A single deletion

Prove the assertion by induction on $h$, with a complete graph for $h=1$. For the rest of this proof rescale masses by dividing vertex masses by $q$ and pair masses by $q^2$. The same rescaling by $q^2$ is understood for $D$.

Let $S$ be the closed neighborhood of a minimum-degree vertex, leaving $J_0=J-S$ of independence number at most $h-1$. Write $f_x$ for the mass of neighbors of $x\in S$ in $J_0$, and $P$ for the mass of edges from $S$ to $J_0$ less the missing-pair mass within $S$. Thus
$$
            0\le P,\quad \sum_{x\in S} f_x/(rq)\le2P,
   \qquad D_{h-1}(J_0)+P\le D_h(J)\le U .
$$
The last inequality about the deletion follows from the identity for $D$, with half the squared deviation of $S$ dropped. Appending $S$ to a partition of $J_0$ of cost at most $D_{h-1}(J_0)$ gives cost at most $D_h(J)$. Hence the row lower bound is inherited. Partition $J_0$ by induction at cost at most $\theta D_{h-1}(J_0)$. All of its row masses are at least one, and their crossing mass is at most
$$
                         e=(1+\theta)(U-P).
$$
If $P=0$, keeping $S$ gives the result. Henceforth $P>0$.

Set $p=(1-e)/2$. In $S$ keep together the set $L$ of vertices with $f_x<p$. These form a clique. Otherwise two nonadjacent members together forbid total mass less than $2p$ in the other rows. The product of the masses available in any two such rows is then greater than $1-2p=e$, with all rows having positive available mass. Uniform independent choices, one from each, have expected edge count below one. Together with the pair this violates the independence bound. The same conclusion with only one other row follows by its positive list size.

Write $H=S\setminus L$, $t=\mu(H)$, $F$ for the edge mass from $L$ to $J_0$, $F_H$ for the corresponding mass from $H$, and $W$ for the missing mass internal to $H$. For $x\in H$ write $m_x$ for the mass of its nonneighbors in $L$. Use $\int_H$ to mean a sum over $H$ multiplied by $1/(rq)$. Then
$$
 P=F+F_H-\int_H m_x-W,\quad
 F\ge\int_H m_x,\quad F_H\ge\int_H m_x+2W,\quad W\le t^2/2 .
$$
The two lower bounds follow from minimum degree. In particular $F\le P$, $F_H\le P+W$. For each $0\le\lambda\le1$,
$$
                \int_H(f_x-\lambda m_x)\le P-\lambda F+W .    \tag{1}
$$

## Where to put a vertex of $H$

Put each $x\in H$ in a row in which it has fewest nonneighbors, considering $L$ and the $h-1$ rows of $J_0$ before any such insertions. Denote this minimum mass by $b$, writing $m=m_x,\ f=f_x$ locally. We will use
$$
\begin{aligned}
 &m\le f,\qquad b\le m,\qquad b^2\le F+e,\\
 &m(2p-f)\le F\qquad(f<2p),\\
 &m\left(b-\frac{e}{1-f/2}\right)\le F
                       \qquad(f<2).                \tag{2}
\end{aligned}
$$
Here is the proof. For $b>0$, choosing one nonneighbor of $x$ in each row cannot give independent representatives. The total crossing mass gives $b^2\le F+e$. Every list in $J_0$ has mass at least $1-f$, and any two have product at least $1-f$, when $f<1$. Thus if $f<2p$, the expectation bound gives
$1\le F/[m(1-f)]+e/(1-f)$, proving the second line. If $b=0$ in this case, then $m=0$ since all the other lists are nonempty.

For the last line, every list in $J_0$ has mass at least $b$, and except for the smallest all are at least $1-f/2$. For $b>0$ and $f<2$ we have
$$
             1\le \frac{F}{mb}+\frac{e}{b(1-f/2)} .
$$
This proves the last inequality, which also holds immediately if $b=0$. In particular it is enough to lower-bound the product of two list masses in $J_0$ by $b(1-f/2)$, even when the two smallest lists are very different in size.

## The scalar target

Let $0\le u_0\le F/P$ and suppose $T\ge t/2$. It suffices to find a single multiplier $\lambda\in[0,1]$, with $\lambda u_0<1$, for which every vertex of $H$ satisfies
$$
          (b+T)(1-\lambda u_0)\le\theta(f-\lambda m-T).        \tag{3}
$$
Indeed insertion costs at most $\int_H b+W\le\int_H (b+T)$, since any additional missing pairs are internal to $H$. Integrate (3) and use (1), $W\le tT$ and $F\ge u_0 P$ to bound that cost by $\theta P$. The inductive estimate in the remaining rows now proves the result.

## Verifying the constants

The program divides $[0,U]$ into 24 equal closed intervals for $P$ and $[0,1]$ into 20 for $F/P$. Write the resulting intervals as $[P_-,P_+]$ and $[u_0,u_1]$. Put
$$
  e_+=(1+\theta)(U-P_-),\qquad p_0=(1-e_+)/2,\qquad
  F_+=P_+u_1,\qquad s=\sqrt{e_+ + P_-u_1}.
$$
Thus $e\le e_+$, $p\ge p_0$, $F\le F_+$, and $b\le s$ by (2) since the upper bound $(1+\theta)(U-P)+Pu_1$ is nonincreasing in $P$.

To bound $t$, start with $p_0 t\le F_H\le P+W$ and $p_0 t\le 2P$. The program requires $p_0>0$ and $2P_+<p_0^2$. Hence $t$ is at most the smaller root of $p_0 t=P_++t^2/2$, so
$$
                   t/2\le T_0=\frac{P_+}{p_0+\sqrt{p_0^2-2P_+}} .
$$
For a refinement, every vertex of $H$ has
$$
             f-m/2\ge d=p_0-F_+/(2p_0).
$$
Indeed put $a=p_0+\sqrt{p_0^2-F_+}$. For $f\ge a$ use $f-m/2\ge a/2\ge d$. For $p_0\le f\le a$, use $f-F_+/(2(2p_0-f))$, a concave lower bound by (2) whose endpoint values are $d$ and $a/2$. Here $F_+>0$. From (1) we have $dt\le P_+(1-u_0/2)+t^2/2$. When this gives real roots and the bound $2T_0$ is strictly below the upper root we may use half the lower root as an additional upper bound for $t/2$. Call the resulting bound $T$.

It remains to check (3) for all vertices with the same multiplier in each box. Subdivide $[p_0,2]$ into 100 equal intervals and include $[2,\infty)$. In each interval $[l,v]$ set
$$
 M_0=\begin{cases}\min(v,F_+/(2p_0-v))&v<2p_0,\\v&v\ge2p_0,\end{cases}
 \quad A=\begin{cases}e_+/(1-v/2)&v<2,\\s&v\ge2.\end{cases}
$$
We have $m\le M_0$, $m(b-A)\le F_+$ and
$$
              b\le b_*=\min\left(s,M_0,\frac{A+\sqrt{A^2+4F_+}}2\right).
$$
Use the same expressions with outward rounding. Write $m'=\min(m,l)$. We have
$f-\lambda m\ge l-\lambda m'$ for $0\le\lambda\le1$. Thus we may use $f=l$, checking only two endpoints. Write $w=\min(l,M_0)$, and set
$$
  w_0 = \begin{cases}
      \min(w,F_+/(b_*-A))&b_*>A,\\
      w&b_*\le A.
  \end{cases}
$$
Round $w_0$ upward, still capping it by $w$. Use the two pairs $(b,m')$
$$
       (b_*,w_0),\qquad
       \big(\min(b_*,A+F_+/w),w\big).
$$
For $m'\le w_0$ the first test suffices. Otherwise $b\le A+F_+/m'\le b_*$. The left hand side of (3) minus its right hand side with that replacement is convex in $m'$ on $[w_0,w]$, and the two endpoint tests suffice. This includes the case when the cap $s$ on $b$ is smaller than the quadratic root.

The script scales the masses in these tests by $1{,}200{,}000{,}000$, rounding upper bounds upward and lower bounds downward. It uses integer square roots to bound both quadratic roots. In the final unbounded interval $M_0$ can be truncated at any value above both $s$ and $l$ for the calculation of $w,b_*$. In each box the script intersects all the constraints on the integer $1000\lambda$ from (3). Each is linear, and a nonempty intersection inside $[0,1000]$ is sufficient. This finite search only restricts our choice of multiplier and does not discretize the graphs or the possible values of $P,F,f,m$.

Run `python -B deletion.py` to check the table.
