# A surplus bound for the largest deficits

**Research draft, 17 December 2026.** Suppose we are in the reduced setting of [the pivot reduction](peeling.md) with $k\ge3$ and $r\ge400$. Thus the graph has independence number $k$ and $kr+1$ points, with $k$ independent pivots. Every point sees one or two pivots in its closed neighborhood, at most $r$ see two, and the other points split into private cliques $C_i$. Write $\rho=1/r$, $R=1/400$, $G=1-\rho$ and $d_i=1-|C_i|/r$. The proposed estimate is
$$
                    \sum_i (d_i-0.104)_+ >0.230 .                    \tag{S}
$$
Use masses $\rho$ for points and $\rho^2$ for pairs. The properties used are the missing-pair and cut bounds of [the two-deficit argument](ranked.md), at this value of $R$ and without the hypothesis on the sum of the first two deficits. In particular $\sum_i d_i\le 1-\rho$ and all $d_i\ge\rho$.

Assume (S) fails and order the deficits decreasingly. For $b=d_1$, $d=d_2$, and $t$ the largest subsequent deficit,
$$
       0\le d\le b\le0.334,\qquad b+d\le0.438,\qquad
       t\le\min(d,0.542-b-d).
$$
These follow by summing the first one, two or three terms, respectively. The calculation covers this entire region. It uses a separate budget for each target and an adjustable weight for the source with the largest deficit. The arithmetic check depends on the graph deductions in this note and its references.

## 1. A weighted criterion

Use the one- and two-support setting of [the pivot reduction](peeling.md) and all the notation in [the credit argument](credits.md). The double assignment minimizes miss mass divided by its own threshold $V_i$. Recall that $x_i$ is the assigned mass in row $i$, $B_i=C_i\cup X_i$, $M_i=W(B_i)$, $\delta_i=x_i-d_i$, $G=1-\rho$ and $F_i=M_i-G\delta_i$. Write $M_{ij}$ for the mass of missing pairs in $B_j$ sent to $i$, so that $\sum_{i\ne j} M_{ij}=M_j$ for each $j$.

Choose weights $\gamma_i\ge1$ for the sources. It suffices to prove at every target $i$ that
$$
                   \sum_{j\ne i}\gamma_j M_{ij}
              \le F_i+(\gamma_i-1)M_i .                            \tag{1}
$$
Indeed summing cancels all weighted terms and gives $G\sum\delta_i\le0$, impossible since $\sum\delta_i=\rho$. This permits a target that produces many outgoing pairs to receive a greater amount, as long as the other rows can absorb the increase for that particular source.

Suppose for each $\xi\ge0$ we have upper bounds $K_{ij}(\xi)\ge0$ on
$$
                 \gamma_j M_{ij}-\int_{B_j}(n_i(z)-\xi)_+ .
$$
Here $n_i$ counts neighbors in $C_i$. Set $K(\xi)=\sum_{j\ne i}K_{ij}(\xi)$. If $\delta_i\in[z_-,z_+]$, put $Z=\min(z_-,(1-R)z_-)$, where $R\ge\rho$. Take $F\ge F_i$. Let $b>0$ and $\xi_0=z_++R+b/2$. Take $b\le1$ throughout. It is sufficient that, for $\xi\ge0$ with $K(\xi)>0$,
$$
 b(\xi-\xi_0)\ \ge\
       \min\left\{F,\ K(\xi),\
          \frac{K(\xi)-(\gamma_i-1)Z}{\gamma_i}\right\}.            \tag{2}
$$
One may ignore $K(\xi)\le(\gamma_i-1)Z$. Keep the comparison for $F=0$ in all other cases with $K(\xi)>0$. The arrival argument proving (7) of the credit note gives
$$
 F_i\ge \min_{\xi\ge\xi_0}
          \left\{b(\xi-\xi_0)+\int_{z\notin B_i}(n_i(z)-\xi)_+\right\}
$$
with strict inequality if there is a positive arrival. The minimizing cutoff can be taken strictly below $\xi_0+F_i/b$ when $F_i>0$. This follows by taking no arrivals when there are no positive values and otherwise applying the strict inequality. A minimizing cutoff can always be taken nonnegative here. In fact $k\ge3$ by the pivot reduction and $\mu(B_i)\le2$, so the outside mass is at least $1\ge b$. For $\xi_0<0$ at least mass $b$ has positive arrival value. A nonnegative cutoff attaining the minimum then gives the strict estimate just stated. At a nonnegative minimizing cutoff, (2) yields (1). In fact
$$
 \min\{F_i,K(\xi)-(\gamma_i-1)M_i\}
 \le\min\{F,K(\xi),(K(\xi)-(\gamma_i-1)Z)/\gamma_i\},
$$
using $M_i=F_i+G\delta_i$ and a weighted average of the two entries on the left. If $K(\xi)\le(\gamma_i-1)Z$, then $K(\xi)\le(\gamma_i-1)M_i$ and (1) follows directly at the minimizing cutoff. When $F_i=0$, one has $\delta_i\ge0$. Adjoining any single point gives $n_i(z)\le\delta_i+\rho$ throughout the outside set. At $\xi=\delta_i+\rho<\xi_0$, the test forces either $K(\xi)=0$ or $K(\xi)\le(\gamma_i-1)Z$. The integral vanishes, giving (1) again.

## 2. Bounding the shortfall at one source

Write $d=d_i$, $\gamma=\gamma_j$, $S=S_{ij}$, $X\ge x_j$, $V=V_j$ and $D=d_jd+\rho(1-d_j-d)$. Follow (1) and (4)–(6) of the credit note, with every required payment multiplied by $\gamma$. Remove a point whenever its ordinary credit $(n_i(z)-\xi)_+$ covers $\gamma$ times its remaining incident mass in these pairs. This only increases the shortfall to be bounded. On the remaining triggers let $u$ be their mass. If $u=0$ there is no remaining demand. Otherwise choose $\lambda\ge0$. For a trigger missing mass $p$ in $C_j$ and $q$ in $C_i$ define
$$
\begin{aligned}
 A(q,p;u)
 &= -u(1-d-q-\xi)_+
          +\lambda(D-u(G-q-u/4))\\
 &\quad +p\left[\lambda(u-q)+(\gamma u-(q-\xi)_+)_+\right]\\
 &\quad +(X-u)
       \left(\gamma u-(q-S-\xi)_+
           -\lambda(q-S+d-\rho-V-(X+u)/2)_+\right)_+ .
\end{aligned}                                                       \tag{3}
$$
The formula for the last line uses $n_i(z)\ge(q-S)_+$ for a nontrigger assignment. If $q-S<0$, the displayed expression still gives an upper bound since both positive parts that reduce it are nondecreasing in $q-S$.

We claim that it suffices to bound $A(q,p;u)$ and each
$$
 t A(q,p;u)+(1-t) A(q',p';u)+\gamma u^2t(1-t),\qquad
          0\le t\le1,\quad q+q'\le1-d                              \tag{4}
$$
by $K_{ij}(\xi)$. Indeed, let nontriggers pay the same fractions as in the proof of (6) there, dividing their available credits by $\gamma u$. Give each trigger effective credit
$$
       (1-d-q-\xi)_++\lambda(G-p-q-u/4+(pq-D)/u),
$$
and each nontrigger assignment of contact $n$ effective credit
$$
       (n-\xi)_++\lambda(n+d-\rho-V-(X+u)/2)_+ .
$$
Their sum by mass is at most the ordinary credit integral by the argument for (6) there. The residual unpaid demand after these credits, allowing negative balances, is at most the average of (3) over the $u$ trigger mass plus $\gamma$ times the missing mass among those triggers.

To maximize this expression, allow arbitrary nonnegative weights on the triggers summing to $u$. For two adjacent triggers the expression is affine when redistributing their combined weight between them. An endpoint does not decrease it. Iterating leaves an independent support, which has at most two members since the other pivots could be retained. The two remaining trigger misses have sum at most $1-d$ by (1) of the credit note. These possibilities give (3) and (4). The original credit and missing-mass inequality was applied before redistributing the weights. Only the last linear-plus-quadratic upper bound is optimized this way.

A separate sufficient condition for zero shortfall is
$$
             1-d-2\xi\ge\max\{S+\gamma X,\gamma(X+m)\},          \tag{5}
$$
where $p\le m$ for the triggers. Apply (2) of the credit note with credits divided by $\gamma$ and the three pair-specific requirements in the proof of that estimate.

## 3. Bounds on a source

In this section $b$ denotes the deficit of a source. Let $d$ be the deficit of another index, $v,w$ their two assignment bounds, and write
$$
    D=bd+\rho(1-b-d),\qquad
    g=e(C_j,C_i),\qquad c=G-d,\qquad s=v/w .
$$
Use the miss bound
$$
   m=\min(v,\sqrt{sg},\rho\max(1,s)+\sqrt{sbd})
$$
from [the ranked argument](ranked.md). Whenever we use $m<c$, we may replace $m$ by any uniform upper bound still below $c$. For a subfamily of assignments to this source with this partner, let $u$ be its mass and $P$ its mass of missing pairs with the private clique of the source. From (2) of that argument
$$
             P\le m u,\qquad
       (c-m)P \le m(D-g)+u(g-m(d-u/4)).                         \tag{6}
$$
Also $(c-p)(c-q)\ge0$ and $pq\le g$, so $p+q\le c+g/c$. Substituting into the integrated inequality there gives
$$
                    u(d-g/c-u/4)\le D-g .                        \tag{7}
$$
If using $a\le d-g/c$, $r_0\ge D-g$ and $a>0$, $16(a^2-r_0)>R^2$, this forces
$$
                 u\le\frac{2r_0}{a+\sqrt{a^2-r_0}} .
$$
In fact (7) applies to every subfamily, and the gap between roots exceeds $\rho$.

Let $h$ be any upper bound on $u$. In (6) use a lower bound $c_0$ for $c$ with $c_0>m$. Let $C$ bound $m(D-g)/(d(c_0-m))$ from above, and $L$ bound $(g-m(d-h/4))/(c_0-m)$ from above. Then
$$
         P\le\min(m u,Cd+Lu).
$$
In particular $L$ may be negative. The step of using $c_0$ was on the left side of (6), before any division. For a chosen $\nu\ge0$ the cost $(P-\nu u)/d$ is at most zero if $m\le\nu$. Otherwise for $d\ge l>0$ an upper bound is
$$
  \min\left\{\frac{(m-\nu)h}{l},\
     \begin{cases}
       C+(L-\nu)h/l & L>\nu,\\
       C(m-\nu)/(m-L) & L\le\nu .
     \end{cases}\right\}.
$$
For $l=0$ keep just the last expression when $L\le\nu$. If $l=0$ and $L>\nu$, one can always use $s h/(4\nu)$ since $p^2\le s g\le s d$ and $4\nu(p-\nu)\le p^2$. The second case maximizes the minimum of two affine functions by intersecting their lines. Take a uniform bound for each partner type, multiply by a bound for its total deficit excluding the source, and sum to get $C_*$. Any subset of the source assignments of mass $y$ has missing mass with the private clique at most $\min(vy,\nu y+C_*)$.

For either $(v',c')=(v,0)$ or $(\nu,C_*)$, the first-crossing bound of the ranked argument gives
$$
  x_j\le A-\sqrt{A^2-2(b+c')},\qquad A=1-R-v',
$$
when $A>0$ and the square root exists. For $b\le b_+$ the version with $(v,0)$ also gives
$$
  x_j/b\le 2/(A+\sqrt{A^2-2b_+}) .
$$
The program takes the minimum over the computed bounds, starting with $x_j\le1$, and permits up to five refinements. It retains one pair $(\nu,C_*)$ to bound the missing mass by $x_j^2/2+\min(vx_j,\nu x_j+C_*)$.

## 4. Arithmetic conventions

The [integer checker](surplus.rs) measures each quantity in millionths. Integer operations are exact and the compiler is run with overflow checks. Upper and lower divisions round outwards, using Euclidean division on signed numbers. The search for a multiplier or a threshold is only a search for a sufficient witness. No conclusion depends on having found an optimal one.

Three types stand for the largest deficit, the second largest and all the others respectively. Ties may be ordered arbitrarily. Intervals $[l_i,h_i]$ and constants $V_i$ and $S_{ij}$ depend on the box. Use $V_i>R$ with $(V_i-R)(V_j-R)\ge h_i h_j$ for distinct indices and $S_{ij}S_{kj}\ge h_i h_k+R$ for distinct $i,j,k$. The code checks every such product, allowing repeated type 2. The two-clique product bound gives the assignment rule and the bound on each assigned miss. The total deficit of type 2 is at most $1-l_0-l_1$. When summing shortfalls into a target of that type subtract its lower deficit bound too.

For $d\in[l,h]$, $b\le b_+$, the bounds used by the code are
$$
 D\le h b_++\min(R,h,b_+)(1-h-b_+),\qquad
 D/d\le
 \begin{cases}
  1-l & l\le R,\\
  b_++R(1-b_+-l)/l & l>R .
 \end{cases}
$$
These use $\rho\le\min(b,d)$ and the fact that the sums of the two upper bounds are below one. To bound (6), split $g/D$ into equal subintervals and use the left endpoint in $D-g$, the right in $g$. In particular $c_0=1-h-\min(R,h,b_+)$ is safe. Every subinterval with $m$ above the smallest slope is checked to have $m<c_0$.

### Shortfalls for a range of source sizes

For the two singletons, (3) is evaluated using upper bounds for $X$, $D$, $p$, $pq$ and $\rho$, the upper bound for $d$ in the first negative term and the lower bound for it in the last line. For a source of type 2, work in an interval $b\in[b_-,b_+]$ with $b>0$. Bound $x_j/b\le\beta$ using Section 3 and, when $b_->0$, also $x_j/b\le X_j^*/b_-$. Take $N\ge D/b$ by the preceding formula with source and target interchanged.

In (3) divide by $b$ and fix $u/b$. Replace $X/b$ by $\beta$ and $D/b$ by $N$. The expression now increases or stays constant as $b$ increases. In particular the term involving $p$ uses $\lambda(u/b-q/b)$, and the last factor after $(X-u)/b$ is nondecreasing in $X,u$. The pair bonus divided by $b$ also increases. Thus use (3) and (4) with $b=b_+$, $X=\beta b_+$, $D=N b_+$, dividing the result by $b_+$. For $pq$ one can still use the unscaled upper bound for $D$ on the box. Take the largest of these ratios and multiply by the total type 2 deficit bound. Using a larger upper bound for $X$ permits a larger $u$ interval but preserves the bound for each real $u$.

### Checking (3) and (4)

Fix a target interval $[l,h]$ and a cutoff $\xi$. By the preliminary removal, test only
$$
  \max(0,1-h-\xi-\gamma(X+m))\le q\le 1-l,\qquad q+q'\le1-l .
$$
For $u$ in a bin $[u_-,u_+]$, put
$$
    d_0=S-l+R+V+(X+u_+)/2 .
$$
Substitute $(q-d_0)_+$ for the expression multiplied by $\lambda$ in the last line of (3). For fixed $q,p$ the result is convex in $u$ if $X-u$ there is replaced by $X-u_-$. Without that replacement, adding $\gamma u^2$ makes it convex. In the latter test it suffices to add $\gamma(u_+-u_-)^2/4$ to the upper bound from the endpoints by linear interpolation. This applies also to (4) since the pair bonus is convex in $u$.

At each such endpoint, replace the coefficient of $p$ by its positive part. With $D_+$ the unscaled bound above take $c_1\ge D_+/m$ when $m>0$ and use the upper bound $m$ through $q=c_1$, then $m c_1/q$. Take $p=0$ when $m=0$. For small $q$, take $\sigma\ge V_j/V_i$ and $c_0\le\min(m/\sigma,c_1)$ and use $p\le\sigma q$ below $c_0$. At the joint use $m$. Use both endpoints of the $q$ range, the knots
$$
         1-h-\xi,\ \xi,\ S+\xi,\ d_0,\ c_0,\ c_1
$$
and five subdivisions of the range below $c_0$ when nonempty. Include all complements with respect to $1-l$ that lie in range. On each resulting interval the expression is convex in $q$ except possibly for the term using $\sigma q$. In particular on the reciprocal branch the factor multiplying $m c_1$ is a maximum of zero and terms of the form $a/q-b$ with $a\ge0$. On the small branch adding $\sigma(1+\lambda)q^2$ gives convexity. Use the additional interpolation error $\sigma(1+\lambda)\Delta^2/4$ on the small branch with subdivision width at most $\Delta$, except at $u=\lambda=0$ where the coefficient is zero.

For each fixed mixing weight in (4), the sum of the resulting endpoint interpolations is affine in $q,q'$ on each rectangle clipped by $q+q'\le1-l$. Its vertices use only knots or complements. If $a,b$ are the two upper bounds and $v=\gamma u^2$, maximizing over the mixing weight gives
$$
               \max(a,b)+(v-|a-b|)_+^2/(4v)
$$
with no second term at $v=0$. This is nondecreasing in $a,b$ separately, so for a fixed knot the program need only test the largest eligible partner value.

### Checking the cutoff

For each source the actual weighted shortfall is nondecreasing in $\xi$. An upper bound at a grid point therefore suffices back to the previous grid point. The program checks (2) using the smaller cutoff and the larger shortfall bound for each step. At the end use $F$ alone on the entire remaining half-line. In the zero-cutoff step, the program uses $-1$ for the lower bound, which only strengthens the test. The checks use closed bins of $\delta_i$ based on $0\le x_i\le X_i^*$, with $x_i$ bounded by the sum of the upper endpoints for $d_i$ and $\delta_i$. The same positive $b$ works for all cutoffs of a bin. Choosing it after the deficit and deviation bounds is legitimate since the graph would have a fixed such bin for each target.

## 5. Coverage and reproduction

The [box file](surplus-boxes.txt) is a list of 243 records. Each records, in order, the endpoints for the largest deficit, endpoints for the second, the common upper bound for all the others, the factor for choosing the $V_i$, the weight of the largest source, the factor for the $S_{ij}$ with nonlargest source, the precision selector and the minimum reported nonnegative slack for (2). All real quantities use millionths.

Run the following from the project root with Python 3.10 or later and a recent Rust compiler.

~~~text
python -B verify_surplus.py
~~~

[The verifier](verify_surplus.py) checks coverage independently of the subdivision rule. Between consecutive endpoints $b_-,b_+$ it takes all rectangles spanning that entire strip. Their second intervals must cover zero through $\min(b_+,0.438-b_-,0.219)$. For every rectangle with second interval $[d_-,d_+]$, its common tail bound must be at least $\min(d_+,0.542-b_--d_-)$. Thus no assumption about the number of subsequent indices enters the cover. The verifier compiles the Rust inequality checker with overflow checks and replays every accepted box with the recorded parameters.

For an independent run of the subdivision algorithm compile [surplus.rs](surplus.rs) with Rust 2021 edition, optimization and overflow checks, then run it without arguments. The original generation used 607 attempts including the boxes further subdivided, with 243 accepted and zero unresolved. The smallest reported lower bound on the slack was $8/10^6$. Geometry and arithmetic are separate checks. Neither establishes that the graph reductions are correct.
