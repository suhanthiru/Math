# Deleting the intersection of closed neighborhoods

**Research notes, 16 December 2026.** This is an alternative approach to the middle orders. It gives necessary conditions on a minimal obstruction to a version of the coloring problem allowing added edges. All the counts here are unscaled. The method by itself does not exclude all obstructions.

## A minimal graph

Fix $r\ge3$, $w=r-1$, $B(t)=t(t-1)/2$, and a graph $G$ arising in one color of a putative balanced coloring. We use in particular
$$
                  W_G(A)\ge w(|A|-r)
$$
on every subset, where $W$ counts missing pairs. For parameters $L$ and $k$, consider graphs $J$ obtained by taking an induced subgraph of $G$ and then adding $E$ edges. Require
$$
\begin{aligned}
  1\le h\le k,\qquad &\alpha(J)\le h,\qquad n=|J|=hr+z,\qquad E<wz,\\
   D(J,h)&=e(J)-hB(r)-(r-1/2)z\le L.
\end{aligned}                                                     \tag{1}
$$
Here $h,z$ are integers and in particular $z>0$. If the coloring exists, there is such a graph with $E=0,\ z=1,\ L=(r^2-r+1)/2$ using [the finite reduction](finite-proof.md). For $r\ge15$ we may take $k<r/2$ by [the full-clique bound](full-lines.md).

Choose $J$ with $h$ least among all graphs satisfying (1) for these fixed $G,L,k$. We have $h\ge2$, since if $J$ is complete then $E=W_G(V(J))\ge w z$ at $h=1$. All neighborhoods below include the vertex itself and refer to $J$. Put
$$
                     a_v=|N[v]|-r,\quad s=\min_v a_v .
$$
Then $s\ge1$. To see this, delete the closed neighborhood $S$ of a minimum-degree vertex, reducing the independence bound by one. If $|S|=r+s\le r$, the strict addition bound persists. At least $B(r+s)$ edges are removed by minimum degree, so $D$ decreases by at least $s^2/2$. This contradicts minimality.

If $1\le j<h$, removing any $jr$ vertices must leave independence at least $h-j+1$. Otherwise $D$ does not increase, since the edges removed number at least $jr(r+s-1)/2\ge jB(r)$, and the bound on additions persists. In particular $\alpha(J)=h$, and for any independent $j$-set $I$, including $j=h$, we have
$$
              |N[I]|\ge jr+1 .
$$
For $j=h$ use domination. In particular nonadjacent $u,v$ satisfy
$$
                    |N[u]\cap N[v]|\le a_u+a_v-1.               \tag{2}
$$

## A deletion test

When deleting $B_0$ with $|B_0|=r-t$ let $A$ be the number of old added edges with at least one endpoint in $B_0$. Suppose it is possible to add at most $C$ edges to the remaining graph to reduce the independence bound to $h-1$. The following two inequalities together are impossible.
$$
  C\le wt+A,\qquad
  C\le (r-t)s+rt-t^2/2+W_J(B_0).                              \tag{3}
$$
Indeed the new surplus in the order is $z+t$ and the number of additions over the induced subgraph of $G$ is at most $E-A+C<w(z+t)$. The removed edge count is at least $(r-t)(r+s-1)-B(r-t)+W_J(B_0)$ by minimum degree. Substitution in $D$ gives the second test, contradicting minimality. The first test can also use the exact positive gap $wz-E$ by allowing $C<wt+A+(wz-E)$. In applications below use
$$
     0\le t<r,\qquad t^2\le 2(r-t)s+2t .                        \tag{4}
$$
Then $C\le wt$ alone suffices.

## Two neighborhoods

Take distinct $u,v$, set $a=a_u,\ b=a_v,\ c=|N[u]\cap N[v]|$. If $c<r$, then for every integer $1\le t\le r-c$ satisfying (4),
$$
                 (a+t)(r+b-c)>wt .                             \tag{5}
$$
Indeed choose $B_0\subset N[u]$ of size $r-t$ containing the entire intersection. Complete the cut from $N[u]\setminus B_0$ to $N[v]\setminus N[u]$. Each independent set now avoids $N[u]$ or $N[v]$ and can be enlarged in the original graph by the corresponding vertex. The cost is at most the left side of (5), so (3) proves the strict inequality. For $t=r-c$ it states $(a+t)(b+t)>wt$.

### Several witnesses

Fix $v$ with $S=N[v]$, and a nonempty subset $T\subset S$. For every $y\in T$ choose a vertex $u_y\in S$ nonadjacent to $y$ and different from $y$. Delete $B_0=S\setminus T$ and complete $T$ to a clique. For each $y\in T$ join it to all members of $N[u_y]\setminus S$. An independent set in the new graph avoiding $T$ can be extended by $v$ in $J$. If it uses $y\in T$ then it avoids $N[u_y]$ in $J$ so it extends by $u_y$. The latter remains valid even when $u_y\in T$, since all other members of $T$ are avoided. Thus one can take
$$
        C=W_J(T)+\sum_{y\in T}|N[u_y]\setminus S|.               \tag{6}
$$
In fact pairs with the same witness need never be filled. When the independent set uses several points of $T$, they must all have that same witness.

## Low-degree cliques

Let $r\ge5$, and let the integer $a\ge1$ satisfy
$$
                  \tfrac32 a(a+1)\le w,\quad (a+1)^2\le w .
$$
On vertices with $a_v\le a$, define $u\sim v$ by $|N[u]\cap N[v]|\ge r$. This is an equivalence relation, and **each class $Q$ is a clique with at least $r$ common closed neighbors**.

Indeed $2a-1<r$, so the clique assertion follows from (2). To prove transitivity, if $u\sim v\sim x$ then $c=|N[u]\cap N[x]|\ge r-a$. If $c<r$ take $t=r-c\in[1,a]$. Then (4) holds since $t^2\le a^2\le2r$, and
$$
           (a+t)^2/t = a^2/t+2a+t\le(a+1)^2\le w .
$$
This contradicts (5). Reflexivity and symmetry are immediate.

For $v\in Q$, write $S=N[v]$. Suppose that fewer than $r$ points are common to the neighborhoods of all members of $Q$. Then at least $a_v+1$ points in $S$ have a witness $u\in Q$ avoiding them. Choose that many as $T$ and use (6). Each witness has at most $a$ neighbors outside $S$, and the total cost is at most
$$
               B(a_v+1)+a(a_v+1)\le w .
$$
But (4) holds with $t=1$, a contradiction.

### A constraint on the other common neighbors

Write $B_Q=\bigcap_{u\in Q} N[u]$. If $x\in B_Q$ and $a_x\le a$, either $x\in Q$, or the transitivity test shows $|N[x]\cap N[v]|< r-a$ for $v\in Q$. On the other hand the intersection contains $Q$, so when $|Q|\ge r-a$ we must have $x\in Q$.

Here is a bound for every class regardless of its size. Assume $h<r$, as can be arranged for the application. For an arbitrary $r$-set $U$, write $A(U)$ for the number of added edges incident to at least one member of $U$. Then
$$
 W_J(U)+A(U)\ \ge\
 \omega=\max\Big\{r-B(h+1),\ \min\{m\ge1:T(r-h,m)\le B(h)\}\Big\}.   \tag{7}
$$
As usual $T(n,k)$ counts the edges in $k$ cliques as equal as possible with total order $n$. There are $h$ independent points outside $U$ in $J$ and together they must meet all of $U$. The first bound follows from the missing-pair inequality on the union with them, observing that at most the old added edges across this cut are lost in the contact count, and all $B(h)$ pairs on the independent points can be counted as missing. For the second, suppose that $l$ edges of this cut are old additions. In the [missed-colors proof](skipped.md), the lower bound on the total number of missed colors counted with multiplicity becomes $r-h-l$. Allow $l$ more parts of size one when balancing the part sizes. This gives $T(r-h,W_G(U)+l)\le B(h)$ and $W_G(U)+l\ge1$, which proves (7).

Suppose $|B_Q|=r$ and put $U=B_Q$. Fix $v\in Q$, with $b=a_v$. We have
$$
        A(U)< L_b=ab+B(b),\qquad
        W_J(U)\ge\omega+1-L_b .                               \tag{8}
$$
Indeed for $S=N[v]$, each of the $b$ points of $S\setminus U$ has a witness in $Q$ by the definition of $B_Q$. Applying (6) gives cost at most $L_b$. Then (3) at $t=0$, with $L_b\le w$, gives the first inequality and (7) the second.

The same reasoning gives a test using a single neighborhood. Let $S=N[v]$ for any $v$ and choose an integer $a\ge0$ with
$$
                (b+1)a+B(b+1)\le w,\qquad b=a_v .
$$
Take $T_0$ to consist of all points of $S$ that have a nonneighbor $u\in S$ distinct from themselves with $|N[u]\setminus S|\le a$. There are at most $b$ such points, by (6) and (4) at $t=1$. If $|T_0|=b$, (8) holds for $U=S\setminus T_0$. Moreover any endpoint $x$ of a missing pair $xy$ in that $U$ must satisfy
$$
             |N[x]\setminus S|\ \ge\ r-ab-B(b+1) .             \tag{9}
$$
Take $T=T_0\cup\{y\}$, with witness $x$ for $y$, and apply (6) and (4) at $t=1$. In particular the stronger of this lower bound and $a+1$ applies to each of at least $m$ vertices in $S$, where $m$ is the least nonnegative integer with $B(m)\ge\omega+1-L_b$. Thus a small number of inexpensive witnesses can force many expensive ones. Neither (8) nor (9) requires an assumption on other classes.

