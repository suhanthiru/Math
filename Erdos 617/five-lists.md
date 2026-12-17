# Five lists with sparse cuts

**Research draft, 16 December 2026.** These bounds concern [the finite calculation](finite-counts.md). A transversal takes one point from each of several pairwise disjoint lists. We seek a transversal without edges. Edges internal to the lists do not matter.

## A general bound

Suppose each list has size at least $p$, and each pair of lists has at most $g$ edges across it. Write $N(S)$ for the number of independent transversals on a set $S$ of lists, with $N(\varnothing)=1$. For any $i\in S$,
$$
 N(S)\ge p N(S-i)-\sum_{j\in S-i}gN(S-i-j).
$$
Indeed, after choosing on $S-i$, a forbidden extension is witnessed by an edge to some list $j$. Count those choices by choosing the edge first. Write $L_0=1$, $L_1=p$, $L_j=pL_{j-1}-(j-1)gL_{j-2}$. If $L_0,\ldots,L_s$ are positive, then for $1\le |S|\le s$,
$$
                N(S)/N(S-i)\ge L_{|S|}/L_{|S|-1}>0 .
$$
To induct, divide the preceding inequality by $N(S-i)$ and use the reciprocal ratio bounds on the subtracted terms. For five lists it suffices that $p^2>(5+\sqrt{10})g$, since the final three polynomials are $p(p^2-3g)$, $p^4-6gp^2+3g^2$ and $p(p^4-10gp^2+15g^2)$.

## A sharper integer bound

**Claim.** Five lists of size at least 15 with at most 30 edges across any pair admit an independent transversal.

Trim each list to 15. For three remaining sublists of sizes $a,b,c$ between 1 and 15, a sufficient condition is that the pair products exceed 30 and
$$
                   F(a,b,c)=abc-30(a+b+c)+60>0.              \tag{1}
$$
This follows from [Bondy, Shen, Thomassé and Thomassen, Theorem 3](https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf) on the nonedges, as in [the four-list note](four-lists.md). The three required tests have last term $900/a$, $900/b$ or $900/c$ in place of 60, all at least 60.

For four lists of sizes $a,b,c,d$ between 1 and 15 with all pair products greater than 30, a sufficient condition is
$$
         abcd-30(ab+ac+ad+bc+bd+cd)+2700+60d>0.                \tag{2}
$$
Indeed choose a point of the last list minimizing
$u(bc-30)+v(ac-30)+w(ab-30)$, where $u,v,w$ are its neighbor counts in the first three lists. By averaging the minimum is at most $30(bc+ac+ab-90)/d$, which by (2) is less than $F(a,b,c)$. For every $0\le t\le1$ this gives
$$
 F(a-tu,b-tv,c-tw)\ \ge\
 F(a,b,c)-t\big[u(bc-30)+v(ac-30)+w(ab-30)\big]>0 .
$$
The omitted mixed terms are $t^2(uvc+uwb+vwa-tuvw)\ge0$. No pair product can reach 30 during the decrease, since at $ab=30$ we would have $F(a,b,c)=60-30(a+b)<0$, and likewise for the other pairs. Apply (1) at $t=1$.

Select any point from the five lists and discard its neighbors from the other four. We first show that if the point has total degree at most seven across the lists, an independent transversal exists. The same holds for degree eight if its degree into each separate list is at most five.

For the first assertion suppose initially that at most six points of any individual list are lost. Increase the losses to a total of seven, still at most six in any list. For the second assertion keep the degree eight and the bound of five per list. In both situations take $d$ largest among the four sizes, so $d\ge13$. In the symmetric part of (2) the coefficient of the product of any two sizes, with the other sizes fixed, is the product of the other two minus 30, which is positive. Thus at fixed total loss, concentrating losses up to the individual limit minimizes that part. Indeed a transfer from a smaller positive loss to a larger one decreases the product of the two affected sizes. For seven losses the extreme sizes are $9,14,15,15$, and for eight they are $10,12,15,15$. With the final term bounded below by $60\cdot13$, the two lower bounds in (2) are respectively 600 and 330. All pair products exceed 30 as required.

The remaining case of degree seven leaves lists of sizes $8,15,15,15$. If there is no independent transversal, each point of the last list, with neighbor counts $u,v,w$ as above, must satisfy
$$
                      2u+v+w\ge8,
$$
and equality requires $u=0$ or $4$. To see this suppose $2u+v+w\le8$. The case $u=4$ already has the asserted form. For $0\le u\le3$ the other sizes after deletion have pair products greater than 30. Given $u$, (1) is minimized by increasing $v+w$ to $8-2u$ and concentrating all that loss in one list. The four values $F(8-u,7+2u,15)$ are $0,75,90,45$, with strict increase if the total loss is smaller. This proves the assertion. Summing over 15 points gives at least 120, while the three cut bounds give at most 120. Equality forces $\sum u=30$ with every $u$ either 0 or 4, impossible.

Consequently, in the absence of an independent transversal all 75 points have degree at least eight. The ten cuts give total degree at most 600. Every point therefore has degree exactly eight and sends at least six edges to one other list. Mark that destination for each point. For a fixed pair of lists let $x,y$ be the numbers marking each other in the two directions. Each is at most five. The cut has at least $6(x+y)-xy$ edges, since at most $xy$ were counted twice. If $x+y\ge8$, this is at least 32, by taking $x=y=4$ for sum eight and using monotonicity up to five. Thus each pair accounts for at most seven marks. There are at most 70 marks in total, contradicting 75. This proves the claim.

## Application

For a visitor supported on five pivots, take the lists of private vertices it misses in those rows. An independent transversal together with that visitor and the untouched pivots would be an independent set of order $k+1$. With $d_1,d_2$ the two largest deficits among its supports, a bound on each cut is $g=r-1+d_1d_2$. The smallest list size $p$ is the miss count in its assigned row. Therefore
$$
 p\le\left\lfloor\sqrt{5g+\lfloor\sqrt{10g^2}\rfloor}\right\rfloor,\qquad
                    p\le14\quad\text{if }g\le30.
$$
Larger upper bounds for $d_1,d_2$ may be used. In particular when $W_*\ge15$ and $g\le30$ the visitor cannot be assigned to a light row.

## Unequal list sizes and counting degrees

Two additional tests are used in the assignment search. The first works with four lists of sizes $x_i$ and individual cut bounds $g_{ij}$. Suppose that every $x_i x_j>g_{ij}$ and put $m=\min_{i<j} g_{ij}$. There is an independent transversal if
$$
 \prod_i x_i-\sum_{i<j}g_{ij}\prod_{k\ne i,j}x_k+
       g_{12}g_{34}+g_{13}g_{24}+g_{14}g_{23}+m^2>0.            \tag{3}
$$
To prove this, relabel so $x_4$ is largest. For the first three lists consider
$$
 F(a,b,c)=abc-a g_{23}-b g_{13}-c g_{12}+m^2/x_4 .
$$
As before, $F>0$ with all pair products exceeding the cut bounds suffices. For example, the test at the first list uses $g_{12}g_{13}/a$ as its last term, which is at least $m^2/x_4$. When $ab=g_{12}$ and $a,b,c$ are nonnegative the function is nonpositive. Indeed if $m>0$ then $a+b\ge2\sqrt{m}$ and $x_4>\sqrt m$ by the initial pair products. The same holds at the other two boundaries. Weighting deletions by the three partial derivatives at the initial sizes, a random choice in list four costs in expectation at most
$$
 [g_{14}(x_2x_3-g_{23})+g_{24}(x_1x_3-g_{13})+
                  g_{34}(x_1x_2-g_{12})]/x_4 .
$$
This is less than $F(x_1,x_2,x_3)$ by (3). The argument after (2) applies without change. The case $m=0$ permits a zero size only at a boundary, where $F$ is again nonpositive. In the application use $g_{ij}=\min(w,x_i+x_j)+d_i d_j$ by applying the missing-pair bound to the two private cliques, first alone and then with the visitor.

For five lists of unequal sizes use the common cut bound $g$. Define $M(S)$ to be the sum over matchings on a set $S$ of list indices, of $(-g)$ to the number of matched pairs times the product of the sizes of unmatched lists. This includes the empty matching and $M(\varnothing)=1$. The ratio proof at the beginning works with $M(S)/M(S-i)$ in place of $L_{|S|}/L_{|S|-1}$, by separating the terms according to which index is matched to $i$, if any. If all these polynomials on nonempty subsets are positive, there is an independent transversal.

Let $p$ be the assigned miss count, hence the smallest list size. Use preliminary lower bounds $p$ in all five entries, raised to $\max(p,W_*)$ at any light row. The assigned entry itself must already meet its lower bound. Fix that entry at $p$. For each size from one to four check positivity of the polynomial on that many smallest lower bounds. If any check fails drop this cost estimate. Otherwise every proper subset polynomial stays positive as the coordinates increase above their lower bounds. Induct by size, since the partial derivative with respect to an entry is the polynomial with that entry omitted. This proves the assertion both for the lower bounds on any subset by comparison with the smallest ones, and for all subsequent increases.

The polynomial on five entries is
$$
        M_5(x)=\prod_i x_i-g\sum_{i<j<k}x_i x_j x_k+
                                                3g^2\sum_i x_i.
$$
It increases strictly with each coordinate, and the coefficient of the product of any chosen pair of coordinates, with the rest fixed, is positive by the three-list check. At fixed total size it is minimized by filling the other four entries to the common upper bound $w-1$ in order of decreasing initial lower bounds, using as much as possible on each in turn. Indeed the entries other than the fixed one can first be sorted in the same order as their lower bounds, since the expression is symmetric. Transfers from smaller entries with slack to larger ones below the ceiling decrease the product of that pair, and preserve the lower bounds. Repeating yields the claimed extreme vector. Ties at the initial minimum allow the assigned entry to be kept fixed as the last entry. Thus increasing one unit at a time in this order, stopping before $M_5$ becomes positive, gives an upper bound on the sum of list sizes in any obstruction. If the starting value is positive even that $p$ is impossible.

Finally a visitor on $j$ supports has at least $\sum_{i=1}^j(w-d_i-x_i)$ neighbors in the corresponding private cliques. Subtracting the baseline degree $w+a$ and taking the positive part gives the excess charged by the calculation. When the partners are not specified, replacing their deficits by the $j-1$ largest available can only relax these bounds. In (3) the sufficient test is applied with the enlarged cut bounds, so no monotonicity of the polynomial in the cut bounds is needed. Similarly the light requirements and degree floors can only weaken.

The small separate check [verify_lists.py](verify_lists.py) verifies the degree cases of the claim by checking 451 four-list sizes and the three-list boundary with the exact three triangle inequalities.
