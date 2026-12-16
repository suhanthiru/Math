# Missing cliques through vertices in the other colors

**Research draft, 16 December 2026.** This extends the [clique degree estimate](clique-degrees.md) to arbitrary vertex sets. The resulting tests concern a hypothetical complete coloring. They do not require an exhaustive enumeration of colorings.

Use $r$ colors on $n=kr+x$ points, where $k\ge4$. The selected color $G$ has independence number at most $k$. Every alternative color $H$ has independence number at most $r$ and clique number at most $k$. Write $w=r-1$, $B(s)=s(s-1)/2$, and $W_G(U)=B(|U|)-e_G(U)$. Put $\deg_G(y)=w+a+e_y$ with $w+a$ the minimum degree, and
$$
 \begin{aligned}
 S&=\sum_y e_y,\qquad \sigma=k-1+x-a,\\
 T_0&=n(n-1)-w\big((3k-2)n-(2k-1)kr\big)-n(w+a).
 \end{aligned}
$$

Let $L_y$ count the alternative colors with **no** $k$-clique through $y$. For every $U$,
$$
 S+\sum_{y\in U}\big((k-2)L_y+2(e_y-\sigma)\big)
 \ \le\ T_0+kW_G(U).                                           \tag{1}
$$
The term $kW_G(U)$ permits charging several rows together.

## Proof by making copies

Fix one alternative color $H$. Write $j_y=k-1-\deg_H(y)$, a signed integer. Call a vertex available when there is no $k$-clique of $H$ through it. For an available vertex set
$$
 p_y=
 \begin{cases}
 j_y(k+j_y-1),&j_y\ge1,\\
 (k-2+2j_y)_+,&j_y\le0.
 \end{cases}
$$
At an unavailable vertex put $p_y=0$. Then $j_y\le0$ in this last case. If $I\subseteq U$ is independent in $H$, then
$$
                \sum_{y\in I}p_y\le (2k-1)kr-(3k-2)n+2e(H).
$$
Indeed for $j_y\ge1$ make $j_y$ extra copies as in the [clique degree estimate](clique-degrees.md). When $j_y\le0$ and $p_y>0$, make one extra copy, which is possible because $y$ lies in no $k$-clique. No two copied groups are adjacent in $H$. The change in $(3k-2)n-2e(H)$ is exactly $p_y$ per chosen point. Apply the original packing estimate to the enlarged graph with its unchanged independence number.

Choose a uniform random order on $U$ and include $y$ in $I$ if it precedes all its neighbors in $H[U]$. Thus for $b_y=\deg_{H[U]}(y)$ the sum of $p_y/(b_y+1)$ over $U$ is at most the same right side. We claim pointwise that
$$
             \frac{p_y}{b_y+1}+\frac{k b_y}{2}
       \ \ge\ (k-2){\bf1}_{y\ {\rm available}}+2j_y.            \tag{2}
$$
For an unavailable vertex the right side is nonpositive. For an available one with $j_y\le0$, this follows at $b_y=0$ by definition, and otherwise from $k/2\ge p_y/(b_y+1)$. For $j=j_y\ge1$ and $b=b_y$, multiply the difference in (2) by $b+1$ to obtain
$$
          \tfrac12 k b(b-1)+(j-1)(k+j-2b-2).
$$
It is nonnegative at $b=0,1$. At $b\ge2$ use $j+b\le k-1$, so $k+j-2b-2\ge1-b$, and $kb/2\ge j-1$. This proves (2).

Sum over $U$ and then all alternatives $H$. Use $\sum_H j_y=e_y-\sigma$, $\sum_H e_H(U)=W_G(U)$ and $\sum_H 2e(H)=n(n-1)-n(w+a)-S$. This proves (1).

## Estimating the number of colors without a clique through a point

For a nonedge $yz$ in $G$ we have
$$
            L_y\ge w-|N_G[z]\setminus N_G[y]|.                  \tag{3}
$$
Every $k$-clique through $y$ in an alternative color is an independent $k$-set in $G$. Hence it meets $N_G[z]$, and its point there lies outside $N_G[y]$. For different colors such points must differ, since the edge to $y$ specifies its color. This proves (3).

In the private row notation of the [finite count](finite-counts.md), let a visitor $y$ miss $p\ge1$ members of $C_i$, where $|C_i|=w-d_i$ and the pivot has excess $v_i$. If $B_i=\sum_{z\in C_i}(e_z-v_i)$, choose the least expensive missed member as $z$. Then
$$
            L_y\ge w-p-(1+d_i+a+v_i)-\lfloor B_i/p\rfloor .
$$
This follows by bounding the part of $N_G[z]\setminus N_G[y]$ in $C_i$ by $p$, and counting all of $z$'s neighbors outside $C_i$. More generally, if $y,z$ are nonadjacent in a set $Y$ and have $m_y,m_z$ nonneighbors there, respectively, then
$$
              L_y\ge |Y|-1-a-m_y-m_z-e_z .
$$

## Optional weights

For each $y$ one can replace $(k-2)L_y+2(e_y-\sigma)$ in (1) by $s(e_y-\sigma)$, where $s$ is any number satisfying
$$
 0\le s\le \min_{\substack{1\le j\le k-1\\0\le b\le k-1-j}}
 \left(\frac{k+j-1}{b+1}+\frac{kb}{2j}\right).
$$
For positive $j$ this is (2) with the right side replaced by $sj$. For nonpositive $j$ the new right side is nonpositive. The choice can be made at each vertex separately before summing over colors. More generally any coefficient in place of $k$ on the term $W_G(U)$ is permissible in this last version if one uses the same nonnegative coefficient on $b/(2j)$ and the option $s(e_y-\sigma)$ at all chosen vertices.

For example, at $r=28$, $k=6$, $x=0$, $a=1$ the coefficient $s=14/3$ is permitted. One can verify it by checking $j=1,\ldots,5$ and $0\le b\le5-j$ in the small formula. Here $T_0=672$ and $\sigma=4$. If $S\ge448$, there cannot be four points of excess at least 18 each. Indeed (1) for those four points would require
$$
             448+(14/3)\cdot4\cdot14\le672+6\cdot6,
$$
which is false. This example uses only the weighted version, without determining the values of $L_y$.

