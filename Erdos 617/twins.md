# An edge bound two points beyond the clique cover

**Research draft, 16 December 2026.** This estimates the cost in the alternative colors of a missing clique through a given vertex. It supplements [the clique degree estimate](clique-degrees.md) and [the bound on arbitrary sets](ucharge.md).

## Two additional vertices

Write $B(n)=n(n-1)/2$. Suppose $k\ge4$, $\alpha(H)\le t$, $\omega(H)\le k$, and $|H|=tk+z$ with $z\ge2$. Then
$$
                    e(H)\ge t B(k)+kz+2k-3 .                  \tag{1}
$$
For $z=1$ the corresponding surplus over $tB(k)+kz$ is at least $k-1$ by [Brouwer's theorem](https://ir.cwi.nl/pub/6791/6791D.pdf) in the complement, since $t$ cliques cannot cover the graph. In fact the bound for $z=2$ is attained for $t\ge2$. Take $t-2$ disjoint $k$-cliques and a component consisting of two more $k$-cliques $A,B$ and two adjacent vertices. Make both extra vertices adjacent to the same $k-2$ members of each clique, and join the remaining two of $A$ to the remaining two of $B$ by all four edges. There is no independent triple in the component and its clique number is $k$.

Prove (1) by induction on $t$ for all $z\ge2$ simultaneously. The hypotheses are impossible for $t\le1$. At a minimum-degree vertex let $S$ be its closed neighborhood of order $s=k+u$. Put $R=V(H)\setminus S$. The graph on $R$ has independence at most $t-1$. For each $y\in S$ put $f_y=|N(y)\cap R|$ and let $D$ be the graph of nonedges in $S$. Thus $f_y\ge d_D(y)$ by minimum degree, and deleting $S$ removes $B(s)+P$ edges, where
$$
 P=\sum_{y\in S} f_y-e(D)\ge0,\qquad
 P\ge\sum_{y\in U} f_y-e(D[U])\quad(U\subset S).
$$
These follow by summing the bound on $f_y$ outside $U$. If $u\le z-2$, induction applies to $R$ and gives (1) since $B(k+u)-B(k)-ku=B(u)\ge0$ for integral $u$.

So $u\ge z-1\ge1$. A counterexample must satisfy, by summing degrees,
$$
                    u(tk+z)<(k+1)z+4k-6.                    \tag{2}
$$
First consider $t\ge3$. Then $u\ge z$ is impossible since $z(2k+z-1)\ge4k+2$. Thus $u=z-1$. By the clique bound $D$ has an edge $xy$. If $f_x+f_y\le k-u$, remove $S$ and the neighbors of $x,y$ in $R$. The number $m$ removed is at most $2k$, and the remainder has independence at most $t-2$. This is impossible for $t-2=1$. Otherwise induction gives the desired bound since at least $m(k+u-1)/2$ edges are removed and
$$
 \tfrac12m(k+u-1)+k(2k-m)\ \ge\ k(k-1)=2B(k).
$$
Indeed the left side is linear in $m$ and suffices at both ends. Hence $P\ge f_x+f_y-1\ge k-u$. Applying the $z=1$ result on $R$, we obtain surplus at least
$$
                B(u)+k-u+k-1\ge 2k-3 .
$$

It remains to treat $t=2$. Now $|R|\le k$ so $u\ge z$. Inequality (2) forces $u=z\in\{2,3\}$. Indeed $z\ge4$ gives $z(k+z-1)>4k-6$, and $u\ge z+1$ at $z=2,3$ violates (2) as well. The graph $D$ is triangle-free, and has no vertex cover of size one since $s\ge k+2$. It therefore has two disjoint edges. For either such edge, the two endpoints must see all of $R$, since an independent triple is impossible. The four endpoints span at most four edges of $D$. Consequently $P\ge2k-4$. Since $R$ is a clique of order $k$ and $B(u)\ge1$, this proves (1).

## Duplicating a vertex

Take $x\in\{0,1\}$, $|H|=tk+x$ under the same clique and independence hypotheses. Write
$$
 D_H=e(H)-tB(k)-(2k-1)x,\qquad j_y=k-1-\deg_H(y).
$$
The Turán and Brouwer bounds give $D_H\ge0$. If $y$ belongs to no $k$-clique, add a new vertex adjacent to $y$ and all its neighbors. This preserves both hypotheses. Apply the one-point or two-point bound to the enlarged graph, using that the number of added edges is $k-j_y$. If $y$ does lie in a $k$-clique then $j_y\le0$. In either case
$$
        D_H\ge (k-1-x)\mathbf1_{\{y\text{ lies in no }k\text{-clique}\}}+j_y. \tag{3}
$$

## Consequences for a selected color

Use a complete $r$-coloring of $n=kr+x$ points as in [the finite count](finite-counts.md). Let $G$ have independence at most $k$ and minimum degree $w+a$ where $w=r-1$. Each alternative color $H$ has independence at most $r$ and clique number at most $k$. Write $e_y=\deg_G(y)-w-a$, $S=\sum e_y$, $\sigma=k-1+x-a$ and
$$
 \begin{aligned}
 A&=\sum_{H\ne G}D_H=\tfrac12\big(E_{\rm cap}-S\big),\\
 E_{\rm cap}&=n(n-1)-n(w+a)-2w\big(rB(k)+(2k-1)x\big),\qquad
 j=k-1-x .
 \end{aligned}
$$
If $L_y$ counts alternative colors with no $k$-clique through $y$, (3) gives
$$
                    jL_y+e_y-\sigma\le A .                    \tag{4}
$$
For a nonedge $yz$ in $G$ let $c$ be the number of common neighbors. Each alternative $k$-clique through $y$ is an independent $k$-set of $G$. It must contain a point in the closed neighborhood of $z$ outside the closed neighborhood of $y$. Different colors use different such points, so $L_y\ge c-a-1-e_z$. Hence
$$
 \begin{aligned}
 e_z&\ge c-a-1-\left\lfloor(A+\sigma-e_y)/j\right\rfloor,\\
 (j-1)(e_y+e_z)&\ge 2j(c-a-1)-2(A+\sigma).
 \end{aligned}                                                   \tag{5}
$$
For a private clique of size $s$ and a visitor $y$ missing $p>0$ of its members, apply (5) with each missed member $z$, using $c\ge s-p$. For two nonadjacent visitors missing $p,p'$ use $c\ge s-p-p'$. These bounds become stronger as a lower estimate of $S$ increases. The $E_{\rm cap}$ used here is the cap from the alternative colors alone, before taking any minimum with another bound on $S$.

## An integer row bound

A useful point in (5) is that **each** endpoint of a missing pair with at least $c$ common neighbors has excess at least
$$
             F(c)=\max\left(0,\left\lceil
                    \frac{j(c-a-1)-A-\sigma}{j-1}
                    \right\rceil\right).                          \tag{6}
$$
Apply the first bound of (5) to the endpoint of smaller excess and bound the other excess below by the smaller. Here $j\ge2$ by $k\ge4$. For a first bound on $A$ use $S\ge q\lambda$ from the disjoint independent sets.

Take $t>d_i$ assigned visitors with a common upper bound $u_0$ on individual misses and a bound $P$ on their total misses of the private clique $C_i$ of size $s=w-d_i$. Abbreviate $d=d_i$, $v=v_i$. Let $b$ members of $C_i$ and $n'$ of the visitors be incident with a missing pair in the union. The private pivot is adjacent to everyone in this union. Set $u=\min(b,u_0)$ and
$$
              R=\max(W_*,w(t-d-1)).
$$
It suffices to try
$$
 \begin{aligned}
 &0\le b\le\min(s-1,P),\qquad 1\le n'\le t,\\
 &R\le B(n')+\min(P,n'u),\qquad b\le n'u .
 \end{aligned}
$$
Indeed at least $R$ pairs are missing and every one touches some visitor. At least $\ell=\lceil b/u\rceil$ visitors miss a private member, interpreting $0/0$ as zero.

Every nonedge has at least $s-b+t-n'$ common neighbors in the union. A nonedge touching the private clique also has at least $s-u$ common neighbors. Write
$$
               y=F(s-b+t-n'),\qquad m=F(s-u).
$$
The sum of visitor excesses on these $t$ assignments plus $B_i$ is at least
$$
                 n'y+\ell(m-y)_+ + b(\max(m,y)-v)_+ .          \tag{7}
$$
Here each endpoint pays its own bound from (6), and only the amounts exceeding the baseline are available at the private vertices. Minimize over the allowed $b,n'$ and use any number of prefixes in order of increasing upper bound on the individual misses, taking the maximum of the results. This uses no payment from another private clique.
