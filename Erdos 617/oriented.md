# Opposite assignments at a pair of pivots

**Research draft, 15 December 2026.** This gives an additional finite test for Erdős 617 in the notation of the [finite proof](finite-proof.md), [nineteen-color note](nineteen.md), and [matching argument](adaptive.md). We count the two directions of assignment together. We then give five exclusions when $r=24$, the current independence bound is $k=6$, the order is $6r$, and $W_*\ge 7$. They correspond to the five return values of the function `resolve24`.

## A cut calculation

Let two private cliques $C_i,C_j$ have sizes $w-d,w-b$, with $w=r-1$. Write $g=e(C_i,C_j)$, so $0\le g\le w+db$. Select three double-support visitors with these supports assigned to $i$, and $n$ others with the same supports assigned to $j$. Denote these sets by $A,B$. For any visitor write $p\le q$ for its two miss counts in assignment order. In particular $p$ counts misses in $C_i$ for $A$, and in $C_j$ for $B$. The cut and clique bounds give
$$
       pq\le g,\quad p+q\le w,\quad
       p\le P=\min(\lfloor\sqrt g\rfloor,w-d-1,w-b-1).
$$
All visitors see both pivots. The miss lists in either clique for two **nonadjacent** visitors on this support are disjoint, or one point of their intersection together with the visitors is independent. The other pivots extend the triple to a forbidden independent set. The same extension proves that the missing graph within $A\cup B$ is triangle-free.

Put $L=w-p-q$ at a visitor. As in (4) of [the nineteen-color note](nineteen.md), the lower bound on missing pairs in the union of the two private cliques and the visitors gives
$$
               g+\sum L\le w+db+W(A\cup B).
$$
Here $W$ is the count of missing pairs in the indicated set. Let $j_0=W(A)\le2$. We want to upper-bound
$$
                           j_0+\sum_{y\in A} p_y .              \tag{1}
$$

Fix a nondecreasing triple of values $p_y\in[0,P]$ in $A$, and put
$$
   q_y^*=\min(w-b-1,w-p_y,\lfloor g/p_y\rfloor)
$$
where a quotient with zero denominator imposes no bound. Then $q_y\le q_y^*$. For a missing pair $y,y'$ in $A$, the sum of their $q$'s is at most $w-b-1$ by disjointness and the common pivot. Thus the sum over all three visitors of $q_y^*-q_y$ is at least the $j_0$-th smallest of the three numbers
$$
                    (q_y^*+q_{y'}^*-(w-b-1))_+.
$$
Call this lower bound $F$, taken to be zero for $j_0=0$.

For a visitor in $B$ with $q=z$, the number of missing pairs it makes with $A$ is at most $u(z)=|\{y\in A:p_y+z<w-d\}|$, again by disjointness and the common pivot. A lower bound on its loss $L$ less this number of missing pairs is
$$
       c=\min_{0\le z<w-d}
           \left(w-z-\min(z,w-b-1,w-z,\lfloor g/z\rfloor)-u(z)\right).
$$
In a missing pair within $B$ the two $q$'s sum to at most $w-d-1$ and the two $p$'s to at most $2P$. The sum of these reduced losses is therefore at least
$$
                     c_2=\max(2c,w+d+1-2P-6).
$$
If the matching number of the missing graph in $B$ is $t$, that graph has at most $t(n-t)$ edges. Indeed the unmatched vertices are independent in the missing graph and each sees at most one endpoint of each matching edge by triangle-freeness. On the matched vertices use Mantel's theorem.

Combining the bounds gives the necessary condition
$$
 g+3w-\sum_{y\in A}(p_y+q_y^*)+F
       +\min_{0\le 2t\le n}\left((n-2t)c+tc_2-t(n-t)\right)
              \le w+db+j_0 .
$$
The function `orientation_bound` tries every possible integer $g$, sorted triple of $p_y$, and $j_0$, retaining the largest value in (1) passing this test.

## Six pivots with 24 colors

Use $w=23$, $x=0$, $k=6$, $W_*\ge7$. The original assignments at the last enumeration stage use actual counts of all light-partner doubles. All rows of deficit zero receive no visitors in the cases below. The numbers $c,h,z$ at an index are the count of assigned visitors, their total support surplus, and the number assigned there with a light partner and support size two. As usual surplus at one visitor is its support size minus two.

### Tests 1 and 2

The deficits are $0,0,0,0,3,b$, with $b=7$ or $8$. Let $i,j$ be the last two indices. The total support surplus is two. The last pivot sees all but one visitor. Row $i$ receives exactly one double with a light partner, which must be the visitor missing the last pivot.

* When $b=7$, the assignments at $i,j$ are $(5,1,1),(11,1,5)$. There are three doubles in $A$ as above and at least five available for $B$. With $n=5$ the cut calculation gives (1) at most three. The light-partner double misses at most one in $C_i$. The triple assigned to $i$ misses at most nine there, by the random transversal bound on its three lists. Indeed the three cuts together have at most $3w+3\cdot7=90<10^2$ edges. Among the five assigned visitors there are at most seven pairs outside $A$'s three internal pairs. Thus $C_i$ and its five visitors form 25 points with at most $3+1+9+7=20$ missing pairs, below 23.
* When $b=8$, the corresponding assignments are $(4,0,1),(13,2,5)$. At least $13-2-5=6$ reverse doubles are available. With $n=6$ the bound in (1) is two. Hence $C_i$ and its four visitors form 24 points with at most $2+1+3=6$ missing pairs, below seven.

### Tests 3 to 5

The deficits are $0,0,0,1,d,b$. Choose the last row as exceptional in [the matching test](adaptive.md) and retain the initial assignments to all nonexceptional rows. Thus all points outside the exceptional clique remaining in $Y$ have the exceptional pivot as a support. Write $a$ for the number assigned at a nonexceptional row and $p$ for an upper bound on their total misses there. For deficit $d'$ at that row put $t=d'+2-a$. We need
$$
       p+B(a)-T(a+2t,6)+t(d'+3)+(t-1)S+S'\le22.               \tag{2}
$$
In the absence of a triple in $Y$ we can use $S'=S$. At a light index $a=p=0$, and $S=5,\ S'=11$ work.

**Test 3.** Here $d=2,b=9$. The total surplus is zero and the last three rows receive $1,3,14$ visitors. Their first row of deficit one has $p\le4$ by the product bound. For the row of deficit two, the sum of misses from one, two or three doubles with the last pivot as partner is at most $5,5,3$, respectively, by `group_limit` in [the nineteen-color argument](nineteen.md). For each other visitor assigned to that row the partner has deficit at most one, giving at most two misses. Thus $p\le9$ at this row. Take $S=S'=5$ everywhere. This satisfies (2), and $6^2>23+2$ suffices for every cut.

**Test 4.** Here $d=1,\ b\in\{8,9\}$. The total surplus is one. Each row of deficit one receives two visitors. One of the four is the unique triple. The least miss of the triple is at most eight. If all lists have at least nine points, each of the three cuts has size at most $32,32,24$, respectively, after arranging the larger two first. The three nonedge densities are therefore at least $49/81,49/81,57/81$. The three-list theorem in [the nineteen-color note](nineteen.md) gives an independent transversal since
$$
          49^2+57\cdot81>81^2,\qquad 49\cdot57+49\cdot81>81^2 .
$$
Thus the triple and a double have at most $8+4=12$ misses. Two doubles have at most eight. Now $S=S'=5$ suffices in (2) and for the pair cuts, since there is no triple left in $Y$.

**Test 5.** Again $d=1,\ b\in\{8,9\}$ and the total surplus is one. The triple is assigned to the exceptional row. One row of deficit one receives a double, the other receives one or two doubles. Each misses at most four members of its private clique by the product bound.

Use $S=4,\ S'=6$ at both rows of deficit one. In (2) with one double the left side is at most $4+8+4+6=22$. With two it is at most $8+1+4+6=19$. For pairs without the triple, $5^2>24$ suffices on all cuts. A pair containing the triple has at most three affected indices, since the exceptional pivot belongs to its support. If there are three, and all their lists exceed the higher thresholds, the three nonedge densities are bounded from below in increasing order by
$$
                    \frac{25}{49},\quad \frac{61}{84},\quad \frac{61}{84}.
$$
Indeed at most two lists have deficit one, and the others have size at least twelve.
These bounds obey $25/49+(61/84)^2>1$ and $(61/84)(1+25/49)>1$. The [three-list theorem](nineteen.md) gives independent representatives. Thus the matching test applies in every case.

