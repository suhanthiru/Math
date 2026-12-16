# A finite count using groups with the same two pivots

**Research draft, 16 December 2026.** This gives the graph arguments for [finite_rows.rs](finite_rows.rs), used by [verify_finite.py](verify_finite.py). The goal is an exclusion for a given number of colors. All the necessary tests concern integers derived from a hypothetical coloring. Failure of a sufficient exclusion passes the candidate to other tests. The width of the remaining gap in the conjecture cannot be inferred from the number of candidates.

## Starting data

Use Sections 1 through 4 of the [finite proof](finite-proof.md), the [full-clique bound](full-lines.md), the [two-pivot argument](two-pivot.md), the [packing bound](packing.md), [near-minimum packing](near-packing.md), [replacement estimates](replacement.md) and the [missed-color estimate](skipped.md). The order and edge induction is the one used at [25 colors](twenty-five.md).

Write $w=r-1$, $B(t)=\binom t2$ and $T(n,h)$ for the least number of edges in a graph on $n$ vertices of independence number at most $h$. All adjacency below refers to one selected color. Write $W(U)$ for the number of missing pairs inside $U$. The least possible index in the finite proof lies between two and $\lfloor(r-1)/2\rfloor$. Check the main exclusion at order $kr+1$ for each index $k$ in increasing order. As in the earlier proof we may take $N_1=w$, $N_2=2w$ and, after the auxiliary test at $3r$, $N_3=3r-2$. The other-color bound on the edge count at $n\le kr$ is $A(n)=B(n)-wT(n,r)$.

After the main exclusion, when $4\le k<\lfloor(r-1)/2\rfloor$, check the graph at order $kr$ with an edge limit one less than the following value.
$$
 \begin{array}{c|l}
 k & \text{value}\\\hline
 4 & A(4r)+1\\
 5 & 5B(r)+B(r+1)-4r+7\\
 6 & 6B(r)+B(r+1)-3r+5\\
 k\ge7 & kB(r)+B(r+1)-3r+4
 \end{array}
$$
For $r\ge29$ cap the value in this table by $A(kr)+1$ before applying the test. An exclusion proves the indicated edge floor at this order for subsequent steps. When the floor exceeds $A(kr)$ use $N_k\le kr-1$. At $k=4$ also check order $4r-1$ at limit $A(4r-1)$, giving $N_4\le4r-2$. These are conditional steps at indices smaller than the least index in the finite proof. The tests of the order bounds and of the lower bound $W_*$ on missing pairs in every $r$-set use the earlier hypotheses separately at each step. In particular, [the color-counting argument](skipped.md) is used only when an independent $k$-set outside the $r$-set is guaranteed.

For one remaining parameter set write $n=kr+x$ with $x\in\{-1,0,1\}$, minimum degree $w+a$, edge cap $M$ and
$$
 E=2M-n(w+a),\qquad \gamma=n-2r-N_{k-2}.
$$
Excesses $e_y$ above the minimum degree sum to at most $E$. An independent set $Y$ of positive size has closed neighborhood of order at least $r|Y|+x$, and nonadjacent $y,z$ have at most $2a+e_y+e_z-\gamma$ common neighbors. Choose $k$ independent pivots minimizing their total excess $\lambda$. As before, a packing of $q$ disjoint independent $k$-sets gives $q\lambda\le E$ and every excess is at most $E-(q-1)\lambda$. Iterate the improvement of $q$ as in [the calculation for 23 and 24](twenty-four.md).

The private clique $C_i$ containing pivot $i$ has size $w-d_i$, with $d_i\ge0$. For its pivot excess $v_i$ all members have excess at least $v_i$. The number of visitors, their support surplus beyond two each, and their incidence counts at the pivots are respectively
$$
 m=k+x+\sum d_i,\quad H=k(a-1)+\lambda-2x-\sum d_i,\quad f_i=1+d_i+a+v_i .
$$
Write $B_i=\sum_{y\in C_i}(e_y-v_i)$ for the above-baseline payment in the private clique. The remaining budget
$$
                    E'=E-\sum_i(w-d_i)v_i
$$
covers all $B_i$ and all visitor excesses together. Deficits are enumerated in increasing order, breaking ties by increasing pivot excess. Every visitor is assigned to a pivot in its support whose private clique it misses least. A light clique has $d_i=0$. The Rust test requires $W_*\ge3$, so every double with a light partner goes to a nonlight row and misses at most one point there, as in the finite proof. Call those doubles marked. Let $c_i,h_i,z_i$ count the assignments, their total support surplus and the marks assigned to $i$. Set $\ell=\#\{i:d_i=0\}$.

The [one-row bound](one-row.md) for $H=0$ is used only with $x\ge0$, as in [the nineteen-color calculation](nineteen.md). If $W_*<3$, the Python driver instead applies the earlier general routine to the whole parameter set, and requires a successful exclusion before proceeding.

## 1. Restrictions at two pivots

For any two pivots $i,j$, write $d=d_i,b=d_j$ and $n_{ij}$ for the number of doubles on this pair. Then
$$
 (f_i+f_j-m-H)_+\le n_{ij}\le \min(d+b,2a+v_i+v_j-\gamma).               \tag{1}
$$
The number of all visitors meeting both is at most the common-neighbor bound and at least $f_i+f_j-m$. At most $H$ are not doubles. The private cliques and the doubles on the pair together have independence at most two, by adjoining all untouched pivots. Their order is at most $N_2=2w$, giving the other upper bound. The sum of the upper bounds at any pivot, each capped also by the other incidence count, is at least $f_i-H$. At $\gamma\ge2a$ at most one zero-excess pivot is in any support, so the incidences there sum to at most $m$.

For a double assigned to $i$, write $p\le q$ for its misses in the two cliques in assignment order. The missed lists are completely joined. With $g=e(C_i,C_j)$ we have
$$
 0\le g\le w+db,\quad pq\le g,\quad p+q\le w,\quad (p-1)(q-1)\le 1+db .
$$
For an arbitrary subset of doubles on these pivots let $Z$ be its number of missing pairs. The missing-pair inequality on both cliques and this subset gives
$$
                 g+\sum (w-p-q)\le w+db+Z .                            \tag{2}
$$
These are the cut estimates of [the finite proof](finite-proof.md) and [the opposite-direction argument](oriented.md). The missing-pair graph among the doubles is triangle-free, and the missed lists at either pivot for two nonadjacent doubles are disjoint. Both facts follow from independence at most two.

Consider only doubles assigned in the same direction, to $i$. Fix the cut $g$, let $P=\min(\lfloor\sqrt g\rfloor,w-d-1,w-b-1)$, and for each $0\le p\le P$ take the largest allowed $q$ under $q\le w-b-1,\ p+q\le w,\ pq\le g$, skipping if it is below $p$. Write $L_p=w-p-q$ and $L_0'$ for the least such loss. If $j$ doubles of this kind have missing-pair matching number $u$, then
$$
 \begin{aligned}
 u(w+b+1-2P)&\le w+db-g+u^2,\\
 u(w+b+1-2P)+(j-2u)L_0'&\le w+db-g+u(j-u).
 \end{aligned}                                                          \tag{3}
$$
Indeed, each matched pair has combined actual $q$ at most $w-b-1$ since the two lists exclude the pivot. Among the matched endpoints there are at most $u^2$ missing pairs by Mantel. Other vertices form an independent set in the missing-pair graph and each has at most one missing pair to the endpoints of each matched edge by triangle-freeness. Apply (2) both to the endpoints and to all $j$ points to get (3).

Use the largest $u\le j/2$ passing (3). Each prefix of length $j$ must satisfy
$$
                   \sum L_p\le w+db-g+u(j-u).
$$
Append one $p$ at a time and for each total loss retain the greatest sum of $p$ values. A state with no smaller loss and no greater sum than another can be dropped. We obtain upper bounds for $\sum p$ and for $\sum p+Z-B(j)$ by adding $u(j-u)-B(j)$ for the latter, maximizing separately over all cuts. Across possible nonlight partners combine their bounds by addition and maximize for each possible total count of ordinary doubles. This allows all pairs between different groups to be missing. By (1) at most $d+b$ entries are needed per group.

Use the [rank bounds](nineteen.md) on individual ordinary double misses and the support estimates of [the finite proof](finite-proof.md). For triples take the two largest other deficits as a relaxation, using both orders for the two other lists. Apply the three-list inequalities of [the nineteen-color note](nineteen.md), the degree bound on total contacts, and the upper bound on a visitor's excess from the disjoint independent sets. For four supports include [the four-list criterion](four-lists.md) and, when applicable, [the bound for lists of length ten](ten.md). For the remaining support sizes the union bound suffices.

For $z$ marks at one row, the marks and that private clique together miss at most $z+B(z)$ pairs. Include the stronger bounds in [the short-list argument](skipped.md) when $W_*\ge8$. For $5\le W_*\le7$ also use
$$
                    B(\ell)+\ell\left\lfloor\frac{W_*}{W_*-4}\right\rfloor.             \tag{4}
$$
Every missing pair has a label among the light partners, with a list of at most three, and each label forms a star. Outside the at most $\ell$ centers there are no missing pairs. The leaf count in [the star argument](stars.md) with no other pairs gives (4) at a single row. In combining these bounds with (2)–(3) and the larger supports allow all intergroup pairs to be missing. Require at least $\max(W_*,w(c-d-1))$ misses for the private clique and any $c>d$ assignments, in particular for the subsets of marks, ordinary doubles, all doubles and all assignments whenever applicable.

## 2. Cost of a prefix in one row

Fix a private clique of size $s=w-d$ and pivot excess $v$. Put $L=(s+\gamma-2a)_+$. Let $t>d$ assigned visitors have actual misses $p_y$ in this clique, with upper bounds $P_y$ from the preceding section. Bounds originally given for ranks may be matched to the corresponding visitors by ordering. Put
$$
 m'=\sum p_y,\quad R=\max(W_*,w(t-d-1)),\quad z'=(R-m')_+,\quad e=B(t)-z' .
$$
At least $z'$ pairs are missing among the visitors, so $e\ge T(t,k)$. For bookkeeping, use charges $e_y^*\ge e_y$ on the visitors, initially just $e_y$. At some steps extra credit is transferred from other cliques. The cost of this row is the sum of these charges plus its own private payment $B_i$. Write $J$ for the sum of just the visitor charges.

### Visitor charges

Use the following bounds from the [row calculation](finite-proof.md), with $C=(1+\lfloor\sqrt{1+8e}\rfloor)\mathbin{\rm div}2$ and $U=(s-a)_+$.
$$
 \begin{aligned}
 J&\ge (t-C)s-ta+Cx-m',\\
 J&\ge t(s-a)-m'-\frac{s-x+\sqrt{(s-x)^2+8(s-x)Ue}}2
                          &&\text{if }s>x,\\
 J+B_i&\ge \left\lceil (t-d+1)(L-v)/2\right\rceil-m'.
 \end{aligned}                                                           \tag{5}
$$
The first two follow by giving each visitor weight $(s-a-p_y-e_y^*)_+$. Every independent subset has weight at most $s-x$ by counting its closed neighborhood, using only its positive-weight members. Thus a proper coloring on at most $C$ colors gives the first, and the weighted calculation in the finite proof gives the second. For the last bound give visitors weight $e_y^*+p_y$ and private members weight $e_z-v$. Every missing pair has combined weight at least $L-v$ by its common neighbors in the private clique. The missing graph has cover number at least $t-d$, since no $r$-clique exists. Apply the first cover inequality of [the packing note](packing.md), or simply the threshold argument there for the total weight, to get the last bound.

In the second line one may use $U=(s-a-(\min P_y+m'-\sum P_y)_+)_+$, since every actual miss count is at least $\min P_y+m'-\sum P_y$. If $b$ visitor charges are known to be at least $v$, replace $2Ue$ in that formula by
$$
                 2Ue-\min(U,v)(e-B(t-b))_+.
$$
Indeed at least $(e-B(t-b))_+$ of $e$ edges touch such a vertex. For fewer edges the same expression is nondecreasing in the edge count.

Each missing pair $y,y'$ of visitors has $e_y^*+e_{y'}^*\ge L-p_y-p_{y'}$. When $z'>0$ use the inequality with the largest possible sum of two misses, and also sum the $z'$ least costs $(L-P_y-P_{y'})_+$ among all pairs and divide by $t-1$, rounding up. There is a further bound. Let $h$ be the smallest integer $0\le h\le t$ with
$$
     z'\le\max\{B(h), B(t)-B(t-\lfloor h/2\rfloor)\}.
$$
Then
$$
                      J\ge \lceil hL/2\rceil-m'.                           \tag{6}
$$
If $L>0$, the weights $(e_y^*+p_y)/L$, capped at one, are a fractional cover of the missing pairs. A cover of no larger weight with values $0,1/2,1$ exists. Choose a uniform threshold $u$ between zero and $1/2$. Map weights below $u$ to zero, those above $1-u$ to one and the rest to $1/2$. This preserves expected weight and always covers. All halves also give a cover, so the least such twice-weight $h'$ is at most $t$. If $j$ vertices have weight one, the edge count is at most $B(t)-B(t-j)+B(h'-2j)$. This is convex in $j$ with endpoints at zero and $\lfloor h'/2\rfloor$, proving (6). The case $L=0$ is immediate.

### Private payments

The following extra test avoids choosing the identities of missed vertices. At threshold $u\ge1$ let $q$ be the smallest nonnegative integer for which
$$
     m'\le \sum_y\min(P_y,u-1)+\sum_{\text{largest }q}P_y-q(u-1).
$$
This exists whenever $m'\le\sum P_y$ and the first $q$ caps in decreasing order reach $u$ if $q>0$. Thus at least $q$ visitors miss $u$ or more. Each of their missed private members $z$ satisfies $e_z-v\ge L-v-p_y-e_y^*$. If $q>0$, sum over these $q$ visitors, obtaining
$$
     J\ge R_u-q B_i/u,\qquad
     R_u=q(L-v)-\min\left(m',\sum_{\text{largest }q}P_y\right).
$$
If $b$ marked visitors in this set of $t$ have charge at least $v$, add $(b-q)_+v$ to $R_u$ when $u=1$, and $bv$ when $u\ge2$, since marked visitors miss at most one. Together with a lower bound $J\ge J_0$ this implies
$$
                  J+B_i\ge J_0+\left\lceil
                    (R_u-J_0)_+ \min(1,u/q)\right\rceil.                  \tag{7}
$$
One can see this by minimizing over the real variable $B_i\ge0$.

Use (5)–(7), taking their maximum where applicable and minimizing over the allowed integer $m'$. The sharper test takes the full row, and the first $d+1$ visitors in order of their upper bounds. An upper bound on $m'$ for the full row also bounds a prefix. Cruder tests can use all prefix sizes with $m'$ replaced by the largest possible value in the monotone bounds. For the $d+1$ prefix one missing pair is guaranteed. If it involves a private member the cost of the prefix is at least $L-v-P_{d+1}$ in increasing order of caps. If each visitor is complete to the private clique, a missing visitor pair costs at least $L$. In particular this charge needs at most one private member.

## 3. Combining rows

In `row` take every possible count $0\le c_i\le f_i$, partition $h_i\le H$ into $c_i$ parts in $[0,k-2]$ and take each feasible number of marks among the zero parts. All the doubles are marked if all other pivots are light. No double is assigned to a light pivot. If a count fails even the tests on arbitrary subsets for every shape of the supports, no larger count is possible. The direct lower bound on the row cost is called `pay`. The excesses of triples are also bounded below by their number times the individual lower bound from the contact counts, called `fee` in total. The budget available to this row is at most
$$
                 E-(w-d_{\max})\lambda-(d_{\max}-d_i)v_i .
$$
There are two independent ways to charge a row at this stage.

* Keep the direct lower bound. The sum of these is at most $E'$.
* If $f_j\le W_*$ at every light pivot, transfer from light private cliques as in [the finite proof](finite-proof.md). Every mark assigned to $i$ can now be charged at least $v_i$. Keep just the triple fee at light rows. At each nonlight row take the maximum of its direct bound, $z_i v_i$ plus the triple fee, and the full-row prefix bound with the marked charges. The sum of these revised costs, called `tr`, is also at most $E'$.

To combine different support shapes for each $(c_i,h_i,z_i)$, take the minima separately of these two costs, the charge on the visitors alone, and the triple fee. Take the maxima of the miss ceiling and the $(d_i+1)$st smallest miss cap where used.

Write $F_L$ for the total incidences at light pivots, $F_N$ for the other incidences, $Z=\sum z_i$ and $c_L$ for the assignments to light pivots. The estimates from [the nineteen-color argument](nineteen.md) give
$$
 \begin{split}
 F_L\ge Z&\ge F_L-\nu H,\quad \nu=2\ \text{if } W_*\ge6,\ \nu=3\ \text{otherwise},\\
 Z&\ge F_L-2H+(2c_L-H)_+\quad (W_*\ge6).
 \end{split}                                                             \tag{8}
$$
A triple with two light pivots must have some list of size at most five. Thus if $W_*\ge6$ it cannot be assigned to a light pivot. At least $(2c_L-H)_+$ triples are so assigned and hence use only one light pivot each. Larger supports of size $j$ contribute at most $j\le 2(j-2)$ light incidences. When $\gamma\ge 2a$, light pivots with $v_i=0$ have total incidence at most $Z+H$ minus the number of nonlight rows with $v_i=0$ and $h_i>0$. Each such nonlight row uses a different visitor with at least three supports which cannot meet any other zero-excess pivot.

### Inexpensive tests before exact totals

Write $P_i$ for the direct lower bound at row $i$. Since $\sum_i(c_i-d_i)_+\ge k+x$, minimize
$$
  \sum_i \left(P_i+\theta h_i-\beta z_i-d_i v_i+\beta f_i{\bf1}_{d_i=0}\right)
  \ \le\ E-w\lambda+(\theta+\nu\beta)H
$$
subject to this relaxed assignment count and the prescribed sum $\lambda$ of pivot excesses. This inequality is necessary by (8). The pairs $(\theta,\beta)$ used are drawn from
$(0,0),(5,0),(13,0),(2,4),(0,10),(9,3),(24,0),(0,40)$.
For each $v_i$ take the minimum for $(c_i-d_i)_+\ge j$ for $j=0,\ldots,k+x$. Add these tables over rows, minimizing over splits of $j$. For unfixed pivot excesses also minimize over their values subject to their remaining sum. Exclude a branch when the minimum already exceeds the indicated budget for one pair of coefficients.

No visitor can have only light pivots if $\ell\le2$, if $\ell\le3$ and $W_*\ge6$, or if $\ell\le4$ and $W_*\ge10$ by [the ten-element list bound](ten.md). In these cases $F_N\ge m$. At every nonlight pivot $i$ we need $z_i\ge 2f_i-F_N-H$, since every unmarked double there has another nonlight pivot. Cap $z_i$ by $f_i$ and require for each $d_i<j\le z_i$
$$
                 j+B(j)-T(j,k)\ge\max(W_*,w(j-d_i-1)).
$$
Use also (4) and the short-list bounds when applicable. The caps must sum to at least the first lower bound in (8).

### Directed counts and exact totals

Write $S_i=f_i-c_i$ for unused incidence slots, $N_{ij},U_{ij}$ for the lower and upper bounds in (1), and $n_{i\to j}$ for the doubles on the pair assigned to $i$. Then
$$
 n_{i\to j}\le \min(U_{ij},S_j),\qquad
 n_{i\to j}\ge N_{ij}-n_{j\to i}.
$$
The reverse count vanishes if $j$ is light. For nonlight $i$ the number of ordinary doubles assigned there lies between $(c_i-h_i-z_i)_+$ and $c_i-z_i-{\bf1}_{h_i>0}$. In addition
$$
        Z-z_i\le m-f_i,\qquad z_i\le m-\max_{j\ne i,\ d_j>0} f_j
$$
for each nonlight $i$, with empty maximum zero. These hold because marks involve exactly one nonlight pivot.

First take separate upper bounds on $c_i,c_i-h_i,h_i,z_i$ over remaining choices. By subtracting the upper bounds at other rows from the respective necessary totals $m,m-H,H,\max(0,F_L-\nu H)$ obtain lower bounds. Substitute these in the slot and directed-count inequalities to remove further options. The exact recursion in `traces` now chooses one option for each row with $\sum c_i=m$ and $\sum h_i=H$. To prune branches take minimum costs and extreme mark counts over all remaining rows for the required total count and surplus, by adding one row at a time. At completion apply both (8) and the zero-excess bound.

At this stage also apply [the replacement test with bounded loads](hall.md), including its strengthened cubic estimate. Select prefixes of the ordered pivots using all the light cliques and possibly some of the cliques with $d_i=1$, leaving at least one unselected pivot. The excess available to pay for adding edges is at most $E'$ minus the direct costs on unselected rows.

## 4. Using just the doubles at one pivot

Apply the [matching and star argument](stars.md) at each nonlight pivot $e$. Let $Y$ consist of $C_e$ and the doubles assigned there. Hence
$$
       |Y|\ge w-d_e+\max(z_e,c_e-h_e).
$$
There are at most $g_i$ doubles with partner $i\ne e$, where
$$
  g_i=\min(S_i,U_{ei},A_i),\qquad
  A_i=\begin{cases}
            z_e &d_i=0,\\
            c_e-z_e-{\bf1}_{h_e>0}&d_i>0.
       \end{cases}
$$
For $g_i>0$ put $u_i=d_i+1-c_i$. When $u_i\ge0$ and $2u_i+1<w$, use the threshold
$$
    Q_i=\left\lfloor\frac{w-1-P_i-B(c_i)+T(c_i+2+2u_i,k)}{1+u_i}\right\rfloor-d_i-3 ,
$$
where $P_i$ now denotes the miss ceiling on the $c_i$ assignments. Otherwise set $Q_i=-1$. If $d_i=c_i=0,\ Q_i\ge3,\ W_*\ge5$ reduce $Q_i$ to three and treat the label as a star.

Allow some missing pairs to have no label. Sum the following allowances to get $R$.

* If $Q_i<0$ allow
$$
 g_i\min\big(1+\lfloor\sqrt{1+d_e d_i}\rfloor,w-d_e-1,w-d_i-1\big)
                         +\lfloor g_i^2/4\rfloor
$$
for the missing pairs between the group and $C_e$ and those inside the group. The latter bound follows by triangle-freeness.
* For distinct $i,j$ allow $g_i g_j$ unless the product test $(Q_i+1)(Q_j+1)>w+d_i d_j$ or the short-list test $d_i=0,\ Q_i\ge3,\ Q_j\ge2$ in either order guarantees a label.

In all other cases give a missing pair a label with list length at most its threshold. A single affected partner has list length zero. The matching argument applies to each eligible label independent of the other labels. For eligible labels other than the $n_*$ stars let $U$ be the sum of $u_i$ and $V$ the maximum of $2u_i+1$, with empty maximum zero. As in the star argument delete $U-j$ vertices for some $0\le j\le U$, keeping at most $Vj$ pairs of those labels, and delete the centers of all but $s$ star labels. We have at least
$$
 w-d_e+\max(z_e,c_e-h_e)-U+j-(n_*-s)
$$
points left. Set $R'=R+Vj$. At most $R'$ missing pairs lack a retained star label. For $s>0$ allow also
$$
                   B(s)+s\left\lfloor\frac{W_*+R'}{W_*-4}\right\rfloor
$$
as in the star argument. This last allowance can instead be $2s$ at $W_*\ge8$, or $s$ at $W_*\ge10$, since three, respectively two, pairs at a single center violate the contact bound in [the short-list argument](skipped.md). If for some $0\le s\le n_*$ the upper estimate is too small for the order for all possible $j$, the trace is impossible. Reducing other thresholds and allowing pairs without a label never requires that any such missing pair have a particular form.

## 5. Moving part of the budget into visitor charges

Protect $b_j$ private members at each row $j$, chosen after seeing the hypothetical graph. For a double assigned to $i$ with partner $j$ charge its excess plus $1/S_j$ of the above-baseline payments on the unprotected members of $C_j$. Only $S_j>0$ is possible, and at most $S_j$ visitors can use this transfer. If the miss counts are $p\le q$ respectively, put
$$
   e_0=(w-d_i-d_j-a-p-q)_+,\qquad
   D=\max(0,v_i-e_0,w-d_j+\gamma-2a-v_j-q-e_0).
$$
The charge in hundredths is at least
$$
            100e_0+
            \left\lfloor100\min\left(1,\frac{(q-b_j)_+}{S_j}\right)D\right\rfloor .       \tag{9}
$$
Indeed $e_y\ge e_0$ by counting contacts. For each missed private member the two-pivot exchange and common-neighbor bound give a payment at least $D$ with $e_y$ substituted for $e_0$ in its definition. At least $(q-b_j)_+$ of them are unprotected. The resulting lower bound on the charge is nondecreasing in $e_y$. When $d_j=0$ also require $q\ge W_*$ and, if $p>0$, $q\le w-W_*$, since a missed point of $C_i$ is adjacent to the entire missed list of $C_j$.

First minimize over the two miss counts for each partner subject to Section 1. At each nonlight row take the mandatory directed counts in Section 3, then the cheapest remaining slots up to the required number of marks and ordinary doubles separately. These prices are added to the triple fee. Use the following four choices of protection, taking the maximum of this sum at each row with any other cost lower bound that uses only the visitor charges and the protected members at that row.

1. Protect no one. Use the lower bound on visitor excesses alone.
2. Protect one member in every row with $c_i>d_i$, choosing a highest payment. Use also the last estimate of Section 2 for the first $d_i+1$ visitors.
3. Protect every member in rows with $c_i>d_i$, and no one elsewhere. Retain the direct cost bound, which for $c_i\le d_i$ uses only the triple fee.
4. Protect every nonlight clique in full. Use the direct cost bound there and the visitor-only lower bound on light rows.

The sum over rows must be at most $100E'$ for each choice. Using the same slot in lower estimates for several different rows merely allows each actual row the least expensive possible choice.

### Keeping the misses as a variable

A further test protects the $b$ highest payments at rows with $c_i>d_i$ and none elsewhere, separately for $b=1,2,3,4$. If fewer members exist, protect them all. Again enumerate the support sizes at each row for its given count, marks and surplus. For each visitor form a table giving a lower bound on its charge for each possible integer $p$ of misses in this row.

* For a double use (9), now minimizing only over $q$ and partners of the required type with positive slots and a positive common-neighbor allowance. Truncate ordinary double tables using their ordered rank bounds.
* For triples and quadruples take the largest two or three other deficits, respectively, as an upper relaxation of the actual partner deficits after sorting. With $s_i$ denoting a miss count and $d_i$ its deficit, every cut between missed lists has at least
$$
               h_{ij}=(s_i s_j-\min(w,s_i+s_j)-d_i d_j)_+
$$
nonedges as in [the four-list argument](four-lists.md). For $p>0$ enumerate each other length from $p$ through $w-1$, imposing $s_i\ge W_*$ at light indices. Require the [three-list inequality](nineteen.md) or, for four lists,
$$
                h_{12}h_{34}+h_{13}h_{24}+h_{14}h_{23}\le2s_1s_2s_3s_4 .
$$
Take the minimum of $(\sum_i(w-d_i-s_i)-w-a)_+$ over the permitted tuples, in units of excess. Increasing the other deficits relaxes the density tests, may drop a light lower bound, and lowers the contact cost. The range up to $w-1$ prevents any unintended decrease in the set of lengths. A zero minimum miss count is allowed at a nonlight row for zero charge.
* For still larger supports simply use zero charge, requiring $p\ge W_*$ at a light row.

Order the tables by their maximum allowed misses. For each prefix of length $t>d_i$, let $b'$ be the sum of the protected payments in this row and $b_i$ the number we intended to protect. If $p>0$ and $b_i>0$, each visitor with those misses has charge at least
$$
             L-v_i-p-\left\lfloor\frac{b'}{\min(p,b_i)}\right\rfloor .
$$
Indeed, each of the $p$ actual missed members needs payment at least $L-v_i-p-e_y^*$, and the largest $\min(p,b_i)$ payments in the clique are protected. This gives the bound by integrality of the actual excess and private payments, using the same argument first with $e_y$ in place of $e_y^*$.

For each $b'$ take the maximum of this bound and the visitor's table entry. Add one visitor at a time, keeping the minimum sum for each total $m'$ of actual misses, subject to the overall miss ceiling. At fixed $m'$ raise that sum if necessary using the visitor-only bounds (5), (6) and the individual missing-pair bound. Then minimize over $m'$, add $b'$ exactly once, and minimize over $b'$. It suffices for a lower bound to cap the answer at $4w+1$ units of excess and try $0\le b'\le4w$, since larger $b'$ alone reaches this cap. Add the independent minimum table entries for visitors after the prefix. Use the maximum of the bounds from the different prefixes and from all the individual table minima together, then minimize over the support shapes at this row. Use hundredths for all these computations. The resulting costs of all rows must sum to at most $100E'$.

## 6. Further restrictions and reproduction

The current program also uses the [degree bound on a clique](clique-degrees.md), [extra group and label tests](finite-extra.md), and the [opposite-direction bounds](oriented.md). These are additional necessary conditions. Apply the bound on the private cliques before choosing the pivot excesses and again after fixing them. In the recursion check the available partner incidences, run the single-row and transfer tests, and reduce the miss ceilings using both directions of assignment. With the new ceilings repeat the single-row and matching tests, try the deletion of centers by partner type, then use the transfer and prefix calculations of Section 5. In the prefix calculation one can stop increasing $b'$ once none of the table entries uses the protected-payment bound to improve the charge. That bound is nonincreasing and $b'$ itself is added to the cost.

From this directory run `python -B verify_finite.py 25 26 27 28` with Python 3.10 or newer and a recent stable Rust compiler supporting integer square root. The Python driver generates all the order and degree tests. It compiles the row test into a temporary directory with overflow checks enabled, and the Rust program reads the parameters from standard input. An unresolved case stops the verification. The induction is justified by the graph arguments, so reproducing a run checks only the stated integer calculation.

The six pivot counters count deficit lists reaching row construction, lists after the first price tests, full pivot assignments reached, assignments passing the first incidence checks, assignments entering the directed-count tests, and assignments reaching the second pass on the rows. The current eight trace counters count joint row choices at successive stages.

1. All joint row choices reached.
2. Those passing replacement and light-incidence checks.
3. Those also passing the incidence matrix and first one-row tests.
4. Those passing [variable matching](variable-matching.md) on the preliminary miss bounds.
5. Those passing the group tests and second one-row check.
6. Those passing variable matching on the revised miss bounds.
7. Those passing the test with one possible center per group.
8. Those passing the transfer calculations. In the revision for order 29, the [shifted cover](shifted.md) is also required here and the updated version of [variable matching](variable-matching.md) is used in stage 6.

The counts depend on which tests are enabled and the order in which they run.

An earlier run for $r=26$ before the extra restrictions passed all 30 parameter sets. It used five trace counters, with the last one counting survivors after the prefix transfer test. Its counters were

```
Pivot counts   43368  2394  199380  199131  196671  169007
Trace counts   2060366  439925  335065  129908  0
```

Thus the proposed exclusion at 26 colors follows subject to the reductions in the proof and the correctness of the implementation. The counters refer to parameter assignments.

## Recheck through 27 colors

The older implementation in this run used seven trace counters. Its last four stages were the preliminary transfers, the group tests with the second one-row check, the more precise transfer calculation and the test with one possible center per group. It did not require variable matching. A Python general case is counted once in the parameter total but only the Rust cases contribute to the counter arrays.

```
 r  sets  general   pivot counts                                trace counts
25    29       1    31006  795  27876  27828  27381  20407     65924 7370 4315 782 645 0 0
26    30       0    43368 1694  87844  87701  87038  72422     666668 99945 51405 28307 20128 0 0
27    34       1    62266 3964 299756 299556 296694 253603     8153271 2701382 1764767 1096284 850365 5 0
```

These totals come from the seven-counter revision. All three orders passed. At 27 colors the five choices left over after the more precise transfer test were excluded by the group and label argument in [the extra tests](finite-extra.md).

## Recheck at 28 colors

The eight-counter run at order 28 passed all 35 parameter sets. There was no Python general case. This run used variable matching and did not require the shifted cover or the later improvement to the threshold using the group test.

```
Pivot counts    84774  7949  880298  878132  869672  768709
Trace counts    63041355 27766314 16286098 4638455 3657046 3213116 3213052 0
```
