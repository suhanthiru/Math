# Extra integer tests for the nineteen-color case

**Research draft, 15 December 2026.** This continues [the finite proof](finite-proof.md). The notation and units are the same. The deductions here are necessary conditions on a hypothetical graph. The integer check only verifies that the conditions cannot all be met in the stated range.

## Order data and inexpensive filters

Use [the two-pivot and three-pivot argument](two-pivot.md) to set $N_2\le2r-2$ for $r\ge17$ and $N_3\le3r-2$ for $r\ge19$. For $r=19$ the auxiliary edge floors for $j=4,5,6,7,8$ at order $jr$ are
$$
 799,\quad 991,\quad 1162,\quad 1334,\quad 1505 .
$$
The first of these exceeds the cap 798 for $j=4$, so $N_4\le75$. Each floor is tested by excluding graphs with one fewer edge, after the $jr+1$ case is excluded at that index.

If $\gamma\ge2a$, no vertex can be simultaneously adjacent to two pivots of zero excess, by the common-neighbor bound. Hence the sum of the $f_i$ over such pivots is at most $m$. If $H_0=0$, also apply [the one-row lemma](one-row.md) with $b=1+d_{j-1}$ for the sorted deficits indexed starting at one. That is the second largest actual deficit from $r$. For $x=0$ the proof applies unchanged until the last inequality. At that step the upper bound is $(2b+1)\sum(h_i-z_i)$ and the lower bound is $w\sum(h_i-z_i)$. If the sum is positive there is still a strict contradiction. Otherwise at least $r$ points form a clique, which is excluded.

The code uses an optional early bound, called `scalable`. It allows up to $d_i$ free visitors per row, drops the mark requirement and allows any number of total visitors **at least** $m$ at total support surplus **at most** $H_0$. For a fixed number above $d_i$, if increasing the surplus does not improve the cost the corresponding option is unnecessary in this relaxation. The full tests still use exact totals.

## Three missed lists

Use [Bondy, Shen, Thomassé and Thomassen, Theorem 3](https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf). Three positive-sized missed lists of a visitor of support three admit no independent transversal. Thus if $\alpha,\beta,\chi$ are lower bounds for the three between-list nonedge densities, at least one of
$$
 \alpha\beta+\chi,\quad\beta\chi+\alpha,\quad\chi\alpha+\beta
$$
is at most one. For lists of sizes $p,t$ with row deficits $d,b$, use the lower bound $1-(\min(w,p+t)+db)/(pt)$ when positive. Taking the two largest partner deficits in both orders only relaxes the test. The vertex itself must satisfy the degree bound of the finite proof.

In particular, a triple with at least two light rows has a miss count of at most five somewhere. Otherwise all these densities are at least $2/3$, which violates the preceding test. If $W_*\ge6$, a triple assigned to a light row therefore has just one light support. Write $c_L$ for the number of visitors assigned to light rows. At least $\max(0,2c_L-H_0)$ of them are triples. Relative to the bound $2H_0+c_L$ for light incidences on all visitors of larger support, we can save two for each such triple. For support size $s\ge4$ assigned to a light row we can save at least one, since $s\le2(s-2)$. Thus the new upper bound is
$2H_0-\max(0,2c_L-H_0)$.

For $H_0=1$, if a heavy pivot is on every support and $c_L=0$, the sole triple has at most two light supports when assigned to that pivot and at most one otherwise. In the latter case there must be a second heavy index on the triple. Also a marked double assigned at $i$ cannot meet any other heavy index, so the number marked there is at most $m-\max_{j\ne i,\ d_j>0} f_j$, with maximum zero on an empty set.

## Several doubles on the same two supports

Fix a receiving row of deficit $d$ and a partner of deficit $b$. Write $g$ for the actual cut size and $p\le u$ for a double's miss counts at the receiver and partner. Then
$$
 0\le g\le w+db,\quad
 p\le P=\min(\lfloor\sqrt g\rfloor,w-d-1,w-b-1),\quad
 u\le \min(w-b-1,w-p,\lfloor g/p\rfloor)
$$
where the last term is omitted at $p=0$. Put $\ell=w-p-u$. For **every** choice of $i$ such doubles, the two-clique bound of Section 5 of the finite proof gives
$$
        \sum\ell \le w+db-g+M_i ,\tag{4}
$$
where $M_i$ is the number of missing pairs among those $i$ doubles. The graph of missing pairs in the group is triangle-free since the untouched pivots could be appended to an independent triple.

Let $n$ be the number in the group and $t$ the matching number in its missing graph. For any subset of size $i$ one has
$$
             M_i\le h(i-h),\qquad h=\min(t,\lfloor i/2\rfloor).
$$
Indeed, take a maximum matching on that subset and remove its pairs successively. Each pair removes at most the current order minus one edges, since its endpoints have no common neighbor. What remains has no edges. The bound is nondecreasing in the matching size up to half the order.

For each feasible $p$ take the largest allowed $u$, giving a lower bound on the loss $\ell$. Sort these lower losses in decreasing order across the group. Each prefix must satisfy (4) using the preceding upper bound on $M_i$. The dynamic program enumerates multiplicities of each lower loss, keeping the largest possible sum of $p$'s for each count and total loss. For equal lower losses the largest possible $p$ suffices. The weaker version `group_limit` uses just $M_i\le\lfloor i^2/4\rfloor$. The resulting group bounds can be combined by distributing the unmarked doubles among the possible partners. In the transfer test, any unmarked doubles with light partners still have $p\le1$ when $W_*\ge3$.

There are two more tests in `group_edges`. A missing pair in this group has disjoint partner missed lists, since otherwise a common missed member extends it with the remaining pivots. Their union avoids the partner pivot, so their two losses sum to at least $w+b+1-2P$. Thus $t(w+b+1-2P)$ is a lower bound on loss at the matched vertices. Test (4) on those $2t$ vertices, then also on all $n$ by adding the least possible loss on each unmatched vertex. Maximizing the sum of $p$'s from the program **plus** $t(n-t)$ gives an upper bound $U_b(n)$ for the misses to the receiving row together with the missing pairs internal to the group.


## Keeping the row counts together

The last test (§5 of the main proof and `matrix_test` in the code) is needed only when $W_*\ge3$ and $H_0\le5$. Take a simultaneous choice of the row counts $c_i$, support surpluses $h_i$, marked counts $z_i$ and lower bounds for direct costs from the first detailed calculation. Here **all** light–heavy doubles are marked. Use the same exact total count and surplus and the necessary bounds on marks. There are only
$$
                s_j=f_j-c_j
$$
unused incidences at partner $j$. In the separate charge on doubles of Section 4, we may use $s_j$ in place of $f_j$, since the charges sharing its private members come only from these incidences. Call this charge $P_y$. It dominates $e_y$, and the sum over doubles plus all other visitor excesses is at most $E'$.

At heavy row $i$ we need $z_i$ light partners and at least $\max(0,c_i-h_i-z_i)$ heavy partners for doubles. For each partner type take the cheapest rate in Section 4 with denominator $s_j$, rounded down in hundredths, and allow that rate $s_j$ times. Sum the cheapest required slots in each category. The slots can be reset for different receiving rows, which weakens the lower bound on the sum of charges. When $h_i=1$, add the least possible excess of a triple as obtained above, including for a light receiving row.

When exactly two heavy rows exist, at either heavy row all unmarked doubles have just one possible partner, of deficit $b$. Put $c=c_i,h=h_i,z=z_i,d=d_i$. For $c>d$ enumerate all multisets of $c-z$ support sizes with total surplus $h$. Let $g$ count their doubles and let $p_j$ be the individual upper bounds for the larger supports. Put $L(z)$ equal to the upper bound from Section 5 for missing pairs in the union of $C_i$ and the marked set. The required number of missing pairs $R=\max(W_*,w(c-d-1))$ satisfies
$$
 R\le L(z)+zg+U_b(g)+B(c)-B(z+g)+\sum_j p_j .
$$
Here and below $U_b(0)=0$. In this bound at most
$$
        \sum_i z_i+2H_0+c_L-\sum_{\rm light} f_i
$$
triples assigned to a heavy row can have fewer than two light supports. Each such triple saves at least one from the original light incidence upper bound. The other triples assigned there have $p_j\le5$ by the three-list test. Maximize over the support choices.

## Paying for independent sets

In the next refinements suppose $f_j\le W_*$ at all light pivots. Then each marked double at $i$ has $P_y\ge v_i$, since its partner misses at least $W_*$ members. The marked set has some independence number $t$, taken as zero for an empty set. If the star condition $2(w-\lfloor\sqrt w\rfloor)>w+6$ holds and $z>0$, we can replace $L(z)$ by the minimum of itself and the maximum, over $0\le q\le\min(z,\ell)$, of
$$
 B(z+1)-B(z+1-q)-T(\min(q+1,z),t)
 +\begin{cases}
 3(\ell-q)+\max(0,z-q-3),&q<\ell,\\
 0,&q=\ell ,
 \end{cases}
$$
where $\ell$ is the number of light rows. Indeed take the $q$ distinct star centers among marked points. Along with one further marked point if available, they already span at least the stated Turán number of edges, all in the pairs counted by the first difference. After removing these centers the remaining triangles cost at most three pairs apiece. If there is any star centered in $C_i$, the stars so centered cost at most $z-q$ pairs in total, and replace at least one allowance of three. This proves the bound. Starting at $t=1$, use the least $t$ that could reach $R$. A weaker lower bound $t=1$ for $z>0$ is always available.

By (3) of the main proof, the marked charges alone total at least
$$
 zv_i+\max\big(0,t(w-d-a-1-v_i)-(w-d)+x\big).
$$
For a row with $h=0,c>d$, this extends to unmarked doubles. Split those into groups by other heavy partner. If there are at least three heavy rows enumerate all splits with group sizes $g_j\le s_j$. Let $b_j$ be partner deficits and let $L'(z)$ denote any applicable upper bound for the marked set with $C_i$. The maximum possible missing-pair count is bounded above by
$$
     L'(z)+B(c)-B(z)+\sum_j \big(U_{b_j}(g_j)-B(g_j)\big).
$$
Use this also to bound $t$ as above. Let $\Delta$ be this upper bound using $t=z$ minus $R$, so any negative value excludes the split. At most $\Delta$ edges between distinct groups or between the marks and the groups are possible, since all those pairs were allowed to be missing. In any group with $g_j>\Delta$, one can choose a point with no such edge and with at most
$$
                 p_j^*=\lfloor U_{b_j}(g_j)/(g_j-\Delta)\rfloor
$$
misses to $C_i$, by averaging. Any subset of these choices can be appended to the independent marked set.

Write $\pi_j$ for the rounded rate on a double in group $j$, in ordinary units. The total charge in this row is at least
$$
 zv_i+\sum_j g_j\pi_j+
 \max\left(0,\ t(w-d-a-1-v_i)-(w-d)+x+
       \sum_{g_j>\Delta}\max(0,w-d-a-p_j^*-\lceil\pi_j\rceil)\right).
$$
Indeed on the independent subset use (3) instead of its baseline rates wherever this improves the total. When the marked set is empty, using no points imposes no restriction since $w-d\ge x$. Minimize over splits. Some cases in the program use just the original cost bound, or just the marked refinement.

## Reserving part of the other rows' charges

Two final tests are made separately for one receiving heavy row $i$ at a time. Write $b=d_j$ for the partner deficit, $p,u$ for the two misses, $e_0$ for the lower bound from Section 4 and
$$
          G=\max(0,v_i-e_0,w-b+\gamma-2a-v_j-u-e_0).
$$

* For $\theta=0,1/3,2/3,1$, keep $\theta$ times the sum of the direct lower bounds on the other rows. In addition take the double charges in row $i$ with the partner's private excess multiplied by $1-\theta$. This uses disjoint fractions of the budget. The lower bound on each such charge is $e_0+\min(1,(1-\theta)u/s_j)G$ by the same minimization as in Section 4. When $h_i=1$ the triple excess lower bound can be added too.
* When $H_0=0$ we can reserve a contribution in each other row $j$ with $c_j>d_j$ using its own visitor costs and at most **one** of its private members' above-baseline costs. Indeed, take $d_j+1$ assigned doubles, choosing marked doubles if there are enough. If the common upper miss bound for them is $P$ (one if all chosen are marked), at least $\max(0,L_j-P-v_j)$ can be reserved by the first missing pair argument of Section 4. For a partner row with positive reservation, at least $\max(0,u-1)$ missed members still have all their above-baseline costs available. Thus use $e_0+\min(1,\max(0,u-1)/s_j)G$ and add the reservations. Keep the original rate when there is no positive reservation.

Each test applies the slot bounds separately, always rounding lower bounds down. Exceeding $E'$ in any one test rules out the joint count choice.

