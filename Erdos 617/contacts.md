# A bound using both ends of a missing pair

**Research draft, 15 December 2026.** Work in the [reduced pivot system](peeling.md) with $k$ independent pivots, independence number at most $k$, and $kr+1$ points, with no clique of order $r$. The points supported on a single pivot $i$ make up its private clique $C_i$, including that pivot. Every other point sees two pivots. There are at most $r$ such doubles.

Write $\rho=1/r,\ G=1-\rho$. Measure vertex and edge counts in units of $r$ and $r^2$, respectively. Use $\mu$ for mass and $W$ for the unordered missing-pair mass within a set. As usual $W(B)\ge G(\mu(B)-1)$. Let $d_i=1-\mu(C_i)$, so that $d_i\ge\rho$ and $\sum d_i<1$. Order the deficits from largest to smallest.

**Proposition.** If $r\ge500$, then $d_1+d_2>0.30$.

This strengthens [the earlier two-deficit calculation](pair.md). The changes are a fractional payment using both endpoints of each missing pair and a separate estimate from the edges between the receiving row and each contributing row.

## Preparing the rows

Suppose $d_1+d_2\le0.30$, and put $R=1/500$. We recall two estimates from [the earlier note](pair.md). For distinct indices $i,j$ write $g_{ij}$ for the edge mass across their private cliques. If a double on those pivots misses masses $p,q$ in the two cliques, the two missed sets must be completely joined. Otherwise the double and those two nonadjacent points extend with the unused pivots to $k+1$ independent points. Applying the missing-pair estimate to the cliques and then to their union with the double gives
$$
           g_{ij}\le\rho+d_i d_j,\qquad (p-\rho)(q-\rho)\le d_i d_j.
$$
Use type 0 for the first row, type 1 for all others. The certificate [contacts.py](contacts.py) takes integers $m=150,\ldots,299$, with
$$
    \frac{m}{1000}\le d_1\le D_0=\frac{m+1}{1000},\qquad
    d_i\le D_1=\frac{300-m}{1000}\quad(i>1).
$$
If $d_1<0.15$, take all rows of type 1 in the case $m=150$. Subscripts 0 and 1 on the capitalized parameter bounds denote types.

For $t\ge1$ specified in the certificate assign each double to a support $i$ at which its miss mass is at most $v_i=\rho+c_i d_i$, with $c_i=1/t$ on type 0 and $c_i=t$ on type 1. The product bound permits this. Write $X_i$ for the assigned set, $x_i=\mu(X_i)$, $B_i=C_i\cup X_i$ and $\delta_i=x_i-d_i$. Thus $\sum_i x_i\le1$ and $\sum_i\delta_i=\rho$.

For a row of type $s$, use $V_s=R+c_iD_s$ and $P_s\ge1$ satisfying
$$
                P_s(1-V_s-R-P_s D_s/2)\ge1 .
$$
Then $x_i\le P_s d_i\le X_s^*=P_sD_s$. Indeed on the clique with any mass $y$ of its assigned points the missing-pair condition gives $y(1-V_s-y/2-\rho/2)\le Gd_i$. If $x_i>P_s d_i$ take the first such mass $y>P_s d_i$, so $y\le P_s d_i+\rho$, a contradiction.

Set
$$
             B_i^*= W(B_i)-G\delta_i\ge0 .
$$
For each type let $S_s>0$ be as in the certificate, with $S_0 S_1\ge R+D_0D_1,\ S_1^2\ge R+D_1^2$.

## Giving each missing pair one target

For a point $y$ write $n_i(y)$ for its mass of neighbors in $C_i$. A missing pair in $B_j$ has either one private and one assigned endpoint, or two assigned endpoints. We call these kinds P and D. Besides $j$, the union of the endpoint supports includes one or two other indices. Choose a **target** $i$ among these such that
$$
 n_i(y)+n_i(y')\ \ge\
 \begin{cases}
             1-d_i &\text{for P},\\
             1-d_i-S_s &\text{for D},
 \end{cases}                                                   \tag{1}
$$
where $s$ is the type of $i$. With one other index there can be no private point there avoiding both endpoints. With two others all pairs between the two lists avoiding both must be edges. These statements use the remaining pivots as above. The cut bound and the product condition on the $S$'s therefore permit the choice.

Let $D_i^*$ be the total mass of pairs given target $i$, including contributions from all source rows $j\ne i$. It suffices to show $D_i^*\le B_i^*$ for every $i$, since the sum of the $D_i^*$ is the full cost $\sum_i W(B_i)$, whereas the sum of the $B_i^*$ is smaller by $G\rho>0$.

## The first estimate at a target

Fix a target $i$ of type $s$. Write $x=x_i,\ d=d_i,\ S=S_s$. Take one interval $l\le d\le h$ from the certificate. Use
$$
 Z=1+l-S-2R,\qquad
 B_i^*\le B(x)=h-x(1-V_s-x/2-R/2).
$$
The latter follows by bounding $W(B_i)$ by $xV_s+x(x-\rho)/2$.

Choose $\beta_0>0$ satisfying
$$
            \frac{X_a^*}{\beta_0}+\frac{V_a}{\beta_0+S}\le1
$$
for each possible source type $a$. Put
$$
 \beta=\max(\beta_0,Z/2-x),\qquad
 T(x)=\tfrac12\beta(Z-2x-\beta).
$$
The certificate ensures $Z-2x>\beta$. We claim
$$
                    \min(B_i^*,D_i^*)<T(x)
                  \quad\Longrightarrow\quad D_i^*\le B_i^*. \tag{2}
$$
Suppose $B_i^*<D_i^*$ and $B_i^*<T(x)$. Take the pairs with this target, multiplying their unit weights by a common factor in $(0,1]$ to give total mass $D'$ strictly between $B_i^*$ and $\min(D_i^*,T(x))$.

For each endpoint $y$ use a probability $t_y$. It is the mass of incident pairs of kind P with these reduced weights, divided by $\beta+S$, plus the analogous mass of kind D divided by $\beta$. Here each incident pair counts with unit $1/r$ before reduction. For an assigned point in a source row of type $a$, these two degrees before division are at most $V_a,X_a^*$ respectively. For a private point only the P degree occurs and is at most $X_a^*$. Thus $t_y\le1$.

Independently add each endpoint to $B_i$ with probability $t_y$. With $L=\rho\sum t_y\le2D'/\beta$, the missing-pair condition gives
$$
 B_i^* \ge \rho\sum_y t_y(n_i(y)-\delta_i-\rho)-L^2/2 .
$$
Indeed each single arrival creates at most mass $1+\delta_i-n_i(y)$ of missing contacts, and missing pairs between arrivals cost at most $L^2/2$ in expectation. Group the linear sum by contributing pairs. By (1) the two adjusted contact masses sum to at least $Z-2x$ for D, and $Z-2x+S$ for P. The linear sum is therefore at least $D'+(Z-2x-\beta)L/2$. Since $L\le2D'/\beta<Z-2x-\beta$, the resulting inequality $B_i^*\ge D'$ is impossible. This proves (2).

## The second estimate at a target

For this estimate all possible source types $a$ must have
$$
 L_1=\min_a(1-V_a-R-X_a^*/2)>0,\qquad
 L_2=\min\{L_1,\min_a(Z-2V_a-X_a^*)\}>0.
$$
Fix a source $j$ of type $a$. On $C_j$ give a point $y$ weight $c(y)=n_i(y)$. At $y\in X_j$ write $p_y$ for its mass of misses in $C_j$ and put
$$
           c(y)=(n_i(y)+d_i-p_y-\rho-x_j/2)_+ .
$$
Then
$$
                \rho\sum_{y\in B_j}c(y)\le \rho+d_i d_j .      \tag{3}
$$
Indeed, apply the missing-pair condition to $C_i\cup C_j$ together with all positive-weight points of $X_j$. If their mass is $u$, there are at most $u x_j/2$ missing pairs among them. Each such point creates at most $1-d_i-n_i(y)+p_y$ missing contacts to the two cliques. The unused allowance on the original union is exactly $\rho(1-d_i-d_j)+d_i d_j-g_{ij}$. The weights on $C_j$ sum in mass to $g_{ij}$, proving (3).

By (1) each P pair in the source with this target has combined weight at least $L_1$, and each D pair at least $L_2$. Sum the weights divided by the respective thresholds over their incident pairs. At a point in $X_j$ the multiplier of its weight is at most $v_j/L_1+x_j/L_2$. At a point in $C_j$ the multiplier is at most $x_j/L_1$, no larger than the preceding bound since $L_2\le L_1$ by construction.

Let $A=\max_a D_a,\ V_*=\max_a V_a$ over source types. On summing (3) with these multipliers we obtain
$$
 D_i^*\le C(x)=
 \frac{(1-l)(h V_*+(t+1)R)}{L_1}
       +\frac{(h A+R)(1-x)}{L_2}.                            \tag{4}
$$
We used $\sum_{j\ne i}v_j\le(t+1)(1-l)$ since $\rho\le d_j$, and $\sum_{j\ne i}x_j\le1-x$.

## Arithmetic

The certificate [contacts.py](contacts.py) uses rational arithmetic throughout. In case $m$ take the first triple of the following table whose first entry exceeds $m$:
$$
  (160,20,0),\ (173,21,1),\ (187,22,2),\ (214,29,4),\ (300,37,7).
$$
The second entry divided by 20 is $t$. The third divided by 50 is added to an upper rational approximation to $\sqrt{D_1^2+R}$ to obtain $S_1$. Then $S_0=(D_0D_1+R)/S_1$. For type 0 the target interval is $[m/1000,D_0]$. For type 1 subdivide $[0,D_1]$ into 32 equal closed intervals. Only type 1 can contribute to a target of type 0. For a type 1 target allow both source types.

It remains to verify the strict inequality in (2) on $0\le x\le P_s h$. On this interval $T(x)-B(x)$ is concave. Where $\beta=Z/2-x$ the quadratic terms cancel, and where $\beta=\beta_0$ the difference is concave quadratic, with the derivatives agreeing at the transition. If both endpoint values are positive we are done.

Otherwise the right endpoint must still pass. Pick a rational splitting point, using the smaller root of $B(x)=C(x)$ only as a guide. Require $T>B$ at the splitting point, which covers the interval to its right. On the left require $T>C$ at both endpoints and at $x=Z/2-\text{rate}$ when in the interval, where $\text{rate}=(hA+R)/L_2$. These tests suffice since $T-C$ has derivative $\text{rate}-\max(\beta_0,Z/2-x)$. This proves (2) throughout by (4).

Run `python -B contacts.py` to check all 4,950 target intervals. The calculation is only for the displayed scalar inequalities.
