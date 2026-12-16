# Excluding a set of $2r-1$ points with independence number two

**Research draft, 15 December 2026.** Suppose a balanced coloring exists. Use the minimal graph $H$ and index $k$ of [the finite reduction](finite-proof.md). For $r\ge17$ we prove that every $2r-1$ vertices of $H$ have an independent triple. Thus $N_2$ can be reduced from $2r-1$ to $2r-2$. In the proof, adjacency without a color specification refers to the selected color of $H$.

The [full-clique estimate](full-lines.md) gives $2k<r$. Write $w=r-1$. For any $r$-set $U\subset H$ there is an independent $k$-set outside $U$ by minimality. Its vertices together must cover $U$ by their neighborhoods, or they could be extended. In particular one sends at least three edges to $U$. As $U$ plus that vertex has at least $w$ missing pairs, $U$ itself has at least two. In fact if **exactly two** pairs are missing in $U$, then $r=2k+1$, and **every** such independent $k$-set has contact counts

$$ 3,\underbrace{2,\ldots,2}_{k-1} $$

into $U$. Indeed each count is at most three, and every two counts sum to at most five by applying the missing-pair bound to $U$ with both vertices. Their total has to reach $r>2k$.

## The only possible configuration

Suppose $R\subset H$ has size $2r-1=2w+1$ and independence number at most two. Its graph $M$ of missing pairs is triangle-free, has maximum degree at most $w$ and independence number at most $w$, since $H$ has no clique of size $r$. It has at least $w^2$ edges by applying the missing-pair bound to $R$. The sum of degree deficits from $w$ is at most $w$. So at least $w+1$ vertices have degree $w$, and two of them are adjacent in $M$.

Their neighborhoods in $M$ are disjoint independent sets $A,B$ of size $w$ with one vertex $v$ left over. Let $A_0,B_0$ be the neighbors of $v$ in them, with sizes $a,b$. Applying the two-missing-pair bound to $A\cup\{v\}$ and $B\cup\{v\}$ shows $a,b\ge2$. No edge of $M$ joins $A_0$ to $B_0$, so

$$ w^2\le e(M)\le w^2-ab+a+b. $$

This forces $a=b=2$, equality throughout, and $r=2k+1$. Thus all pairs across $A,B$ other than $A_0\times B_0$ belong to $M$.

## Accounting for the other colors

Each of the $w$ other colors has at least $|R|-r=w$ edges on $R$. Hence each has exactly $w$, forming a matching. Two edges meeting at a vertex would allow deleting at most $w-1$ points to reach an independent set of size at least $r+1$ in that color. Each matching has one isolated point. By the degrees in $M$, each point of $A_0\cup B_0$ is isolated in one distinct color and all other isolates occur at $v$.

Take any point $y$ outside $R$. In each of these colors it must meet either the isolate or both endpoints of some matched pair. Otherwise the isolate and one avoided point per pair could be added to $y$. Call a color single for $y$ if $y$ has just one edge to $R$ in that color. This edge goes to its isolate. At most one single color can have isolate $v$. If $p_y$ of the four colors with isolates in $A_0\cup B_0$ are single for $y$, its number of selected-color edges into $R$ is at most

$$ (2w+1)-2w+1+p_y=2+p_y. $$

Two points sharing a single color must be joined by that color. They can avoid it on choosing one point from every matching edge, so together with those $w$ points they need it on their own edge. In particular no two points share two single colors.

## The contradiction

The case $k=2$ is already impossible by the first section or the $2r$ argument of the finite reduction. By minimality there is an independent set $X$ of size $t=k-1$ outside $R$, since $|H\setminus R|=(k-2)r+2$. If any point of $B\setminus B_0$ avoided $X$, appending it to $X$ would give an independent $k$-set outside $A\cup\{v\}$. That point sends just one edge there in the selected color, contradicting the contact counts at the start. The same holds with $A,B$ reversed.

Consequently $X$ must send at least $2(w-2)=4t$ edges into $R$. But $\sum_{y\in X}B(p_y)\le6$ for $B(s)=\binom{s}{2}$, since every pair of the four single colors occurs together at most once. Thus $X$ sends at most $2t+\sum p_y\le3t+6$ edges into $R$. This is impossible since $t=(r-3)/2\ge7$.

## Consequence for three pivots

For $r\ge19$ we can also take $N_3\le3r-2$. Indeed suppose $J$ has $3r-1$ vertices and independence number at most three. The preceding result gives minimum degree at least $r$ by deleting a closed neighborhood. The complementary Turán bounds in the other colors give

$$ 2e(J)\le(3r-1)(3r-2)-2(r-1)(3r-2)=3r^2+r-2. $$

Thus the excesses $e_y=\deg_J(y)-r$ sum to at most $2r-2$. Two nonadjacent points have at most $2+e_y+e_z$ common neighbors because their common nonneighbors form a clique of size at most $r-1$.

Choose independent pivots minimizing $\lambda=\sum e_y$ on a triple, which exists by the two-pivot bound. If every degree in $J$ is $r$, then $\lambda=0$. Otherwise some other color has strictly fewer than $[(3r-1)(3r-2)-(3r-1)r]/[2(r-1)]=3r-1$ edges. Its complementary Turán minimum is $3r-2$, so it is a union of $r$ cliques as equal as possible. Thus $r-1$ disjoint independent triples exist in $J$. In either case $\lambda\le2$. If $\lambda=2$, every vertex has excess at most two since the other $r-2$ disjoint triples consume at least $2r-4$.

As in [Section 4 of the finite proof](finite-proof.md), write $|C_i|=w-d_i$ for the three private cliques, $D=\sum d_i$ and $H_0$ for the number of visitors of support three. There are $m=2+D$ visitors and $D+H_0=2+\lambda$ by the incidence count. Assign each visitor to a support it misses least, writing $p$ for its number of misses there. Each $r$-set in $J$ has at least $r-6$ missing pairs. Indeed, outside it is an independent triple by the two-pivot result. The triple sends at least $r$ edges to the set, so the missing-pair inequality on their union gives the stated bound.

Every visitor has $p\le6$. For doubles this follows from $(p-1)^2\le1+d_i d_j$ when $p>0$. For a triple, write $p_i$ for the three miss counts. For $p>0$, taking uniform members of the missed lists must give at least one edge. Each cut between two of the cliques has at most $p_i+p_j+d_i d_j$ edges by the missing-pair bound with the visitor included. Therefore

$$ 1\le \sum_{i<j}\frac{p_i+p_j+d_i d_j}{p_i p_j}
\le \frac6p+\frac3{p^2}, $$

since $D\le3$ when there is a triple. This is impossible at $p\ge7$.

If $\lambda=2$ then any visitor with $p>0$ shares at least $w-4-6\ge8$ neighbors with a missed member of its assigned clique. This contradicts the upper bound of six. Also two visitors complete to their assigned clique cannot be nonadjacent by the same bound. We obtain three cliques, impossible on $3r-1$ points.

Now $\lambda\le1$ and $D+H_0\le3$. No visitor can be assigned to deficit zero by the $r-6$ bound. All doubles have $p\le2$, and if their other support has deficit zero then $p\le1$ by the product bound on the two miss counts, since the other miss count is at least $r-6$.

If two or more deficits are positive then $H_0\le1$. A row of deficit one cannot receive two visitors. Its union with them would have at most $6+2+1$ missing pairs, fewer than $r-6$. If there is a row of deficit two, then $D=3$ and $H_0=0$, and it cannot receive three visitors since $3\cdot 2+3<r-6$. This accounts for at most $D$ visitors, impossible.

If precisely one deficit is positive, it receives all $D+2$ visitors. There are at most $3-D$ triples and doubles miss at most one there. The enlarged row has order $r+1$ and at most

$$ (D+2)+5(3-D)+B(D+2) $$

missing pairs. For $D=1,2,3$ this is respectively $16,15,15$, less than $w$. The case $D=0$ has nowhere to assign the visitors, completing the proof.
