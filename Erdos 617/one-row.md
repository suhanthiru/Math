# A matching obstruction with one unrestricted row

**Research draft, 15 December 2026.** Consider an induced subgraph in a selected color of a hypothetical balanced coloring with $r$ colors. Write $w=r-1$ and $B(s)=s(s-1)/2$. On any set $U$ there are at least $w(|U|-r)$ pairs missing this color, since in each other color we must delete at least $|U|-r$ points to obtain an independent set. Denote this missing-pair count by $W(U)$.

Suppose we have $kr+1$ vertices with independence number at most $k$ in the selected color, and $k$ independent pivots such that every other vertex sees at most two of them. The vertices seeing only pivot $i$, together with the pivot itself, form a clique $C_i$, since two nonadjacent members could replace the pivot. All remaining vertices see two pivots and are called doubles. Write $b_i=r-|C_i|\ge0$.

**Claim.** Let $b\ge1$ be an integer and $S=\lfloor\sqrt{w+(b-1)^2}\rfloor$. If

$$ (b+1)(b+S+2)<w, \tag{1} $$

then at least **two** indices have $b_i>b$. No bound on the largest deficit or the total number of doubles is needed.

For instance, at $r=18$ this requires two deficits of size at least two. The clean pivot hypothesis always holds for $k=r$ on the full vertex set if the pivots are a monochromatic $r$-clique in a different color. Each outside point must see all $r-1$ colors other than the clique color. The claim also applies when the pivot cliques come from restricting such a set to the residual component of a color with isolated full cliques.

## Proof

Suppose every index except possibly index 1 has $b_i\le b$. Call the other indices light. Each double whose two supports are light is assigned to the one of them where it misses fewer clique members, with ties settled arbitrarily. If it misses $p,q$ in those two cliques, all pairs between the missed sets are edges, or an independent set of size $k+1$ results on keeping the other pivots. Applying the bound on $W$ to the two cliques plus the double gives

$$ (p-1)(q-1)\le 1+(b_i-1)(b_j-1). $$

In particular $\min(p,q)\le b+1$ under our assumptions, also when one or both deficits are zero. Indeed for $b=1$ the right side is at most two, and for $b\ge2$ it is at most $1+(b-1)^2$.

Let $a_i$ count doubles assigned to light index $i$. We have $a_i\le b_i$, since the clique with $b_i+1$ such doubles would have at most $(b_i+1)(b+1)+B(b_i+1)<w$ missing pairs by (1). Put $h_i=b_i-a_i$. After these enlarged light rows are removed, the remainder $Y$ consists of $C_1$ and the doubles seeing pivot 1. Its size is

$$ |Y|=r+1+\sum_{\rm light} h_i. $$

Every missing pair $x,y$ in $Y$ has one or two light indices in the union of its pivot supports. In the case of one such $i$, every vertex of $C_i$ must see at least one of $x,y$. In the case of two such indices $i,j$, the members of $C_i$ and of $C_j$ avoiding both points must be completely joined across the two lists. Both statements follow by using the untouched pivots. For these two cliques the cut has at most $w+(b_i-1)(b_j-1)$ edges. If $b=1$ and both deficits are zero, the cut bound is $w+1$ instead of $w$, but in this case a double or outside vertex sees at most one point in either of the two full cliques. More precisely, a double seeing pivot $1$ and a light pivot with deficit zero misses $r-1$ members in that light clique. For a missing pair involving two such indices the lists each have size at least $r-2$, which is impossible by the cut bound since (1) implies $r\ge 10$. Thus in all cases we can assign the missing pair to a light index $i$ such that

$$ |N(x)\cap C_i|+|N(y)\cap C_i|\ge r-b_i-S. $$

Let $M_i$ be the graph on $Y$ of missing pairs assigned to $i$. If $M_i$ has a matching of size $t$, apply the bound on $W$ to $C_i$, its $a_i$ assigned doubles, and the $2t$ matching endpoints. We obtain

$$ w(a_i+2t-b_i)\le a_i(b+1)+t(r-b_i+S)+B(a_i+2t), $$

or equivalently

$$ t(w+b_i-2a_i-S-2t)\le wh_i+a_i(b+1)+B(a_i). $$

For $t=h_i+1$ this would imply

$$ w\le (h_i+1)(b_i+S+2)+a_i(b+1)+B(a_i)
\le (b+1)(b+S+2), $$

contradicting (1). Thus the matching number of $M_i$ is at most $h_i$.

By the [Tutte–Berge formula](https://homepages.cwi.nl/~lex/files/tutteb.pdf), there is a set $Z_i$ of $z_i\le h_i$ points whose removal leaves components with sum of the floors of their half-orders at most $h_i-z_i$. A component contributing $d$ has at most $B(2d+1)$ edges. Thus the number of edges left in $M_i$ is at most $(2b+1)(h_i-z_i)\le w(h_i-z_i)$.

Now take $Y'=Y\setminus\bigcup_i Z_i$. The upper bound just proved gives $W(Y')\le w\sum_i(h_i-z_i)$, whereas $|Y'|\ge r+1+\sum_i(h_i-z_i)$. The lower bound on $W(Y')$ contradicts this, as required.
