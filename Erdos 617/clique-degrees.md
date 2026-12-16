# A degree bound for a clique using the other colors

**Research draft, 16 December 2026.** This is an additional combinatorial bound for the [finite calculation](finite-counts.md). The proof uses a weighted version of the minimum-degree argument in [the packing estimate](packing.md).

## An independent set with vertices of small degree

Suppose $k\ge4$ and a graph $H$ on $n$ vertices has independence number at most $t$ and clique number at most $k$. If $I$ is any independent set, put
$$
        D_H(I)=\sum_{y\in I}(k-1-\deg_H y)_+.
$$
Then
$$
       (3k-2)n-2e(H)+kD_H(I)\ \le\ (2k-1)kt .                    \tag{1}
$$

First deal with $D_H(I)=0$. In the proof of the general lemma of [the packing estimate](packing.md) with $g=k-1$, one can use $\min(q,\alpha(H))$ in place of the number $q$ of disjoint $k$-cliques. Indeed the only step requiring a drop of one in this term deletes a whole closed neighborhood containing a $k$-clique. Both the packing number and the independence number then drop by at least one. Every other step uses only that the term cannot increase. Bounding this minimum by $t$ gives (1).

Here is a short way to get the general result. For each $y\in I$ put $j_y=(k-1-\deg_H y)_+$. Replace $y$ by $1+j_y$ pairwise adjacent copies with the same neighbors outside this group. The independence number is unchanged, since an independent set uses at most one copy of each point. Any clique using a newly copied point has order at most $1+j_y+\deg_H y=k$, since two different groups of copies have no edges between them. The number of added edges at $y$ is $j_y\deg_H y+B(j_y+1)$. Thus the change of $(3k-2)n-2e(H)$ at $y$ is $j_y(k+j_y-1)$. Apply the zero-deficiency bound, with the empty independent set, to the enlarged graph. This proves (1) even with $kD_H(I)$ replaced by $\sum_{y\in I}j_y(k+j_y-1)$.

### Direct deletion proof

For $D_H(I)>0$ proceed by induction on $n$, using the case just proved whenever applicable. First retain in $I$ only vertices of degree at most $k-2$. Choose a vertex $v$ of minimum degree among all vertices with at most one **open** neighbor in $I$. Every vertex of $I$ qualifies. Write
$$
 S=N_H[v],\qquad s=|S|=k-j,\qquad j\ge1,\qquad H'=H-S.
$$
Now $|S\cap I|\le1$. If present, this one vertex contributes at most $j$ to $D_H(I)$ by the choice of $v$. Every edge from $S$ to $I\setminus S$ increases the remaining deficiency by one. Let $m$ be their number. Thus
$$
            D_H(I)-D_{H'}(I\setminus S)\le j-m.
$$

Although $v$ need not have minimum degree in the full graph, any $z\in S$ of smaller degree must have at least two neighbors in $I$. At least one is outside $S$. There are at most $m$ such $z$, and their degree shortfalls from $s-1$ are at most $k$ each. Consequently the number $R$ of edges removed satisfies
$$
 2R=\sum_{z\in S}\deg_H z+e_H(S,V\setminus S)\ge s(s-1)-km .
$$
The drop on the left of (1) is at most
$$
      (3k-2)s-s(s-1)+kj=(2k-1)k-j(j-1)\le (2k-1)k .
$$
Since $\alpha(H')\le t-1$, induction proves (1).

## Application to a clique in the selected color

Use a **complete** edge coloring on the $n=kr+x$ vertices of the finite calculation. No redundant edges are discarded in this application. Suppose $G$ is the selected color with $\alpha(G)\le k$ and every alternative color has independence at most $r$. Thus every alternative color has clique number at most $k$. Let $C$ be a clique in $G$. For each $y\in C$,
$$
 \sum_{H\ne G}(k-1-\deg_H y)_+\ \ge\
       \big(\deg_G y-(r+k-2+x)\big)_+ .
$$
Indeed the sum of the degrees across all colors is $n-1$. Apply (1) with $I=C$ in each of the $w=r-1$ other colors. Summing gives
$$
   2e(G)+k\sum_{y\in C}\big(\deg_G y-(r+k-2+x)\big)_+
         \le n(n-1)-w\big((3k-2)n-(2k-1)kr\big).               \tag{2}
$$
In particular for $x=0$ this is the ordinary edge cap from the other colors with a penalty of $k/2$ edges per unit of excess above $r+k-2$ on any one clique.

If the minimum degree in $G$ is $w+a$, write $e_y=\deg_G y-w-a$ and let
$$
 T_0=n(n-1)-w\big((3k-2)n-(2k-1)kr\big)-n(w+a),
 \qquad \sigma=k-1+x-a .
$$
Given an initial upper bound $E$ on $\sum e_y$, and a lower bound $q\lambda$ from disjoint independent sets in $G$, every private clique of size $w-d_i$ and minimum excess $v_i$ must satisfy
$$
       q\lambda\le\sum_y e_y\le
       \min\big(E,T_0-k(w-d_i)(v_i-\sigma)_+\big).               \tag{3}
$$
This can cap $v_i$ before the assignments are enumerated. Once all pivot excesses are fixed one can also use the least resulting upper bound in the total budget. The penalties at different private cliques cannot simply be added.

For example, at $r=27,\ k=5,\ n=135,\ a=2$ one has $T_0=270$ and $\sigma=2$. A private clique of size 17 and minimum excess 4 would force total excess at most $270-5\cdot17\cdot2=100$. This rules it out if 25 disjoint independent five-sets each have excess at least 9.
