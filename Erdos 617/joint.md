# Joint payments for a missing pair

**Research draft, 16 December 2026.** This is a proposed improvement on [the linear rule](linear.md), using [the new two-deficit estimate](ranked.md) and [the cubic partition estimate](curved.md). This note reuses the normalization, the initial repair and the sampling inequality of [the short-list proof](focused.md). The scalar checks in [joint.py](joint.py) depend on the graph arguments given here and in the linked notes.

## 1. Dividing the pivots

Suppose $r\ge600$ and there is a coloring of the edges on $r^2+1$ vertices in which every color graph has independence number at most $r$. Use [the full-clique estimate](full-lines.md) and [the pivot reduction](peeling.md). They give $kr+1$ vertices with independence number $k$ in a selected color, no $r$-clique and $k$ independent pivots. The points meeting only pivot $i$ in their closed neighborhoods form a clique $C_i$, including the pivot. All remaining points are doubles, meeting two pivots, and there are at most $r$ of them.

Use $\rho=1/r,\ R=1/600,\ G=1-\rho,\ G_0=1-R$. Vertex mass is measured in units $\rho$, unordered edge mass in units $\rho^2$. Write $\mu$ for vertex mass, $W$ for internal missing mass and $e$ for edge mass in the selected color. Write $\int$ for summation with measure $\rho$ per vertex. By the other colors, on every subset
$$
                       W(U)\ge G(\mu(U)-1).                   \tag{1}
$$
In particular, with the deficits $d_i=1-\mu(C_i)$ in decreasing order, [the ranked estimate](ranked.md) gives
$$
                 d_1+d_2>0.36,\qquad \sum_i d_i+\rho\le1.
$$

Make the first two indices heavy. Set
$$
               a=0.089,\qquad w=0.274,\qquad \beta=0.320 .
$$
For a light index $i$ let $m_i^\circ$ be the mass of doubles meeting $i$ and a heavy index, recalculated at each step. Make $i$ heavy whenever
$$
                         d_i/a+m_i^\circ/w>1.
$$
Each move uses a new deficit and a disjoint mass of doubles becoming internal to the heavy indices. Thus with $h$ final heavy indices, $D_L$ the remaining sum of light deficits, and $p_0$ a lower bound on the final internal mass, we have
$$
 \begin{aligned}
  &2\le h\le12,\qquad 0\le D_L\le0.64,\\
  &p_0=w(h-2-(0.64-D_-)/a)_+,\qquad
                   m_i^\circ\le w(1-d_i/a).
 \end{aligned}                                                \tag{2}
$$
Here $D_-$ is a chosen lower bound on $D_L$, and $11>0.64/a+1/w$. Use $t_+=\max(t,0)$.

## 2. Filling the light rows

Choose $V$ by $h$ as in the program. The relevant parameters are set after the heavy indices have been chosen. Use the assignments in Section 1 of [the short-list proof](focused.md). Assign each light–light double to a light index where its misses in the clique have mass at most $a+\rho\le V$. This is possible by the two-clique product bound. Assign a heavy–light double to its light index $i$ whenever its miss mass there is at most $V$. The remaining such doubles are triggers at $i$, with lists of the points of $C_i$ avoiding them.

While some subset of triggers at $i$ has mass $t$ with union of lists of mass $l$ and $t>\beta l$, move one trigger with **smallest list among all current triggers at that index** into the assigned set $X_i$. These are the extra moves. Put $x_i=\mu(X_i)$, let $l_i$ be the maximum of $V$ and all miss masses at that index among assigned points, and let $m_i$ be the final trigger mass. Set $p_i$ equal to the maximum ratio $t/l$ on nonempty subsets of the remaining triggers, or zero when there are none. Thus $0\le p_i\le\beta$. By [fractional assignment](completion.md), distributions on the trigger lists can be chosen with total probability at any point of $C_i$ at most $p_i$.

Use a number $P(d,v)$ satisfying $P(1-R-v-Pd/2)\ge1$, $1\le P\le2$, and write $P=P(a,V)$, $\eta=P-1$. As in (2) of the short-list proof a mass $y$ of outside points missing at most $v$ each in $C_i$ satisfies
$$
           y(1-v-y/2-\rho/2)\le Gd_i,\qquad
           y\le P(d,v)d_i\quad(d_i\le d).
$$
For the second inequality use the first mass just above the proposed bound if such a mass exists. Just before a last extra move, take a violating subset of union mass $l$. Then $V<l<w/\beta$, and $d_i\le a(1-\beta l/w)$. Using a subfamily of mass in $(\beta l,\beta l+\rho]$ gives
$$
                 \beta l(1-R+a/w-(1+\beta/2)l)<a .
$$
The left side is concave and at least $a$ at $L=0.278$ and $w/\beta$, so $l<L$. All assigned points and this violating set miss at most $l$ in the clique. Consequently
$$
      l_i\le l,\qquad
      x_i\le P(d,l)d_i-\beta l+\rho\quad(d\ge d_i).
$$
In particular $x_i\le Pd_i-\beta V+\rho$ by interpolation between $P$ and $P(a,L)$ as in (3) of the short-list proof. Without any extra move $x_i\le Pd_i$.

Let $\sigma$ be the constant chosen by the program, and put
$$
 H_i=Gd_i-x_i(1-l_i-x_i/2-\rho/2).
$$
We use the following estimates with $0<\lambda\le1$.
$$
 \begin{aligned}
 0\le W(C_i\cup X_i)-G(x_i-d_i)&\le H_i\le\lambda(Pd_i-x_i),\\
 H_i&\le d_i-2\sigma x_i,\qquad x_i+l_i\le0.280.               \tag{3}
 \end{aligned}
$$
The first two inequalities count all missing pairs involving the assignments. For the $\lambda$ bound without extras, take $\lambda\ge1/P$ and use the defining inequality of $P$. For extras subdivide $V\le l\le L$ into 4,096 closed intervals $[l_-,l_+]$. Use
$$
 d=a(1-\beta l_-/w),\qquad
 c=\big(P(d,l_+)-(\beta l_- -R)/d\big)_+,\qquad y=cd .
$$
Thus $d_i\le d,\ x_i/d_i\le c,\ x_i\le y$. Check $c<P$, $y+l_+\le0.280$ and
$$
 \lambda\ge\max\left(\frac1P,\frac{1-c(1-l_+-y/2-R/2)}{P-c}\right).
$$
The ratio with $x_i/d_i$ in place of $c$ lies between its endpoint values. This proves (3), since $1-L-Pa/2-R/2\ge2\sigma$ and $V+Pa\le0.280$ are also checked.

## 3. The graph left over

Let $Y$ consist of the points outside the enlarged light rows $C_i\cup X_i$. Its mass is $h+z$ with
$$
                    z=\rho+D_L-\sum x_i.
$$
All sums in this section involving light indices run over the final light indices. Take a box $D_-\le D_L\le D_+$ and $u\le z\le v$. With $p_0$ as in (2) use
$$
 \begin{aligned}
 D_{\min}&=\max(D_-,u-R,-v/\eta),\qquad
 D=\min(D_+,1-p_0+v),\\
 W_0&=1-p_0+v-D_{\min},\quad L_0=\eta D+v,\quad H=\lambda L_0.
 \end{aligned}
$$
Then $D_{\min}\le D_L\le D$, $\sum m_i\le W_0$, $\sum(Pd_i-x_i)\le L_0$ and $\sum H_i\le H$. Indeed the mass of all doubles is at most one, including the internal heavy–heavy ones, the assignments and the remaining triggers. Also $-\eta D_L\le z\le D_L+R$. With
$$
 J_0=1-\max(Pa,w/2)-R/2,\qquad V_0=V-R/\beta
$$
use the initial load bound (5) in the [short-list proof](focused.md), with the improvement in Section 2 of [the linear rule](linear.md). Its proof applies since (2) and the last extra move give the same bounds on $m_i$ and $x_i$ used there. Thus
$$
 \begin{aligned}
 \sum p_i&\le p=\min(W_0/V,\ W_0/J_0+(1/V_0-1/J_0)L_0),\\
 y=\sum d_i p_i&\le q=\min(ap,\beta D),\\
 j_0=\sum d_i m_i/(1-d_i)&\le
 q_0=\min\left(q,\frac{(aW_0)(wD)}{(aW_0+wD)(1-a)}\right).
 \end{aligned}                                                   \tag{4}
$$
Use zero for a quotient with both numerator and denominator zero here. The last bound follows from $m_i/(1-d_i)\le p_i$ and
$$
        d_i m_i\le c^2a m_i+(1-c)^2w d_i\qquad(0\le c\le1),      \tag{5}
$$
by summing, then minimizing over $c$. The latter inequality follows by dividing by $aw$ and using $d_i/a+m_i/w\le1$.

### Repair cost

As in [random completion](completion.md), draw one independent random replacement in $C_i$ for each trigger at $i$ from the distributions at load $p_i$. Add edges in $Y$ from that trigger to all neighbors in $Y$ of its representative and between triggers of different light indices whose representatives conflict. An independent set in this repaired graph extends using one drawn point per triggered index and the pivots elsewhere among the light indices, so the new independence number is at most $h$. Choose a realization costing at most the expected number of additions. Write $E$ for its added edge mass and
$$
 D_Y=e(Y)-Gh/2-(1-\rho/2)z,\qquad
 \mathcal R=\sum p_i e(C_i,Y)+\sum_{i<j}p_i p_j e(C_i,C_j).
$$
By the tight subsets of lists used in (7) of the [short-list proof](focused.md),
$$
           E\le\mathcal R - V\sum p_i(p_i(1-d_i)-m_i).
$$
For $p_i>0$ the whole trigger set gives $p_i\ge m_i/(1-d_i)$, and all triggers have lists of mass greater than $V$, giving $m_i\ge Vp_i$. We use
$$
 \begin{aligned}
 V\sum p_i(p_i(1-d_i)-m_i)
 &\ge \frac{V(1-a)(y-j_0)^2}{a(D-(1-a)j_0/w)},\\
 R\sum p_i^2+\sum (d_i p_i)^2
 &\ge \frac{R y^2}{a(D-Vy/w)}+\frac{y^3}{pD}.
 \end{aligned}                                                   \tag{6}
$$
Indeed $\sum d_i^2\le a(D-\sum d_i m_i/w)$ by (2). Apply Cauchy–Schwarz with $p_i-m_i/(1-d_i)$ or with $p_i$, using the two lower bounds $(1-a)j_0$ and $Vy$ on $\sum d_i m_i$. The last term follows from Hölder applied to $(d_i p_i)^2,p_i,d_i$. Terms with zero denominator can be replaced by zero.

### A partition of $Y$

Use (8) of [the short-list proof](focused.md) for disjoint groups of masses $1+\delta_i$ with internal missing masses $M_i$, included independently with probabilities $\pi_i$. With $l=\sum\pi_i,\ b=\sum \pi_i\delta_i$, the expected edge mass across included groups is at most
$$
 \sum\pi_i M_i+
 \rho\left[\frac{l^2-\sum\pi_i^2}{2}+(l-1)b+\sum\pi_i(1-\pi_i)\delta_i\right]
 +\frac{b^2-\sum(\pi_i\delta_i)^2}{2}-Gb_+.                        \tag{7}
$$
This uses both linear lower bounds in complementary Turán at the number of included groups. We also use it in the final extension.

Take any partition of $Y$ into $h$ parts at original cost $M_0$ in internal missing pairs. Include its parts with probability $s$, and the light cliques $C_i$ with probabilities $t p_i$, where $1/h\le s\le1,\ 1\le t\le1/\beta$. The left side of (7) is at least $s^2(D_Y+M_0-\sum_{\rm heavy}\delta_i^2/2)+st\mathcal R$ since $s\le t$. Use $b=sz-ty,\ l\le sh+tp$ and $1\le l\le1/(2R)$. The term $\rho(l-1)b+b^2/2-Gb_+$ is at most $(-b)_+^2/2$. In the term $(l^2-\sum\pi_i^2)/2\ge0$ replace $\rho$ by $R$ before separating the subtractions. With $\mathcal S,\mathcal Q$ lower bounds from (6) this gives
$$
 \begin{aligned}
 sD_Y+tE &\le (1-s)M_0+K(t,s),\\
 K(t,s)&=\frac{R((sh+tp)^2-hs^2)}{2s}+R(1-s)v_+\\
     &\quad+\max\left\{\frac{(ty-su)_+^2-t^2\mathcal Q}{2s}-t\mathcal S\right\}.
 \end{aligned}                                                     \tag{8}
$$
The maximum is over $0\le y\le q$, $0\le j_0\le\min(y,q_0)$.

In a bin $l_1\le y\le l_2$ take $l_2$ in the positive term, $l_1$ for the two negative terms. In the first quotient of (6) this means using $(l_1-j_0)_+^2$. If $l_1\le q_0$ simply use zero. Otherwise, for $c=(1-a)/w$, the minimum of $(l_1-j)^2/(D-cj)$ occurs at
$$
                      j=\min(q_0,l_1,(2D/c-l_1)_+),
$$
by differentiation. Thus using $(l_1-q_0)_+^2$ in the numerator and rounding this minimizing $j$ down in the denominator is safe.

Write $K_t=K(t,1)$. At $t=1$ reduce $K_1$ by $(u-q)_+(1-R(h+p)-v_+/2)_+$, retaining the saving at $b>0$. The direct upper bound on $D_Y$ and an upper bound on $D_Y+E$ are
$$
 \begin{aligned}
 K_0&=R\binom h2-(1-hR)u_++\max(u^2,v^2)/2,\\
 X&=\min(K_1,(1-\beta)K_0+\beta K_{1/\beta}).
 \end{aligned}
$$
Here $K_0$ uses (7)'s underlying edge bound on $Y$ alone. By quadratic Turán, $D_Y+E\ge0$. Exclude boxes with $X<0$.

Every partition at repaired cost at most $D_Y+E$ has original cost at most $D_Y+2E\le K_2$. By (1) each part has mass at least $q_{\min}=1+u-K_2/G_0$. The minimum repaired cost is at most $\theta(D_Y+E)$. One may always use $\theta=1$ by [neighborhood deletion](deletion.md). If $q_{\min}>0$ and $v_0=X/q_{\min}^2\le0.165$, [the cubic estimate](curved.md) permits $\theta=0.105+0.825v_0+11v_0^2$.

Consequently the minimum **original** cost is at most
$$
  M=\min\left\{K_2,\ \theta X+\frac{\beta K_{1/\beta}}{1-\beta},
   \ \min_s\frac{K(t,s)+(t\theta-s(1+\theta))_+ X}{t-1}\right\},
             \quad t=1/\beta.                                    \tag{9}
$$
For the second bound use $E\le K_t/(t-1)$ from $D_Y+E\ge0$. For the third, use the minimizing repaired partition in (8) and substitute $E\ge M_0-\theta(D_Y+E)$. Any tested choices $1/h\le s\le1$ suffice. Set $B=M-\min(G_0 u,u)$. Exclude $B<0$ by (1). From now on fix a minimizing original partition of $Y$. Call these its heavy rows, without any requirement that the heavy pivots retain their original cliques.

## 4. One budget for single points and pairs

We have a partition of all points into the heavy rows and the enlarged light rows. For any such row $B_i$ of mass $1+\delta_i$ let
$$
          M_i=W(B_i),\qquad F_i=M_i-G\delta_i\ge0 .
$$
The total $\sum_i F_i$ is smaller than $\sum_i M_i$ by $G\rho>0$. On heavy rows $\sum M_i\le M$ and $\sum F_i\le B$. On light rows $F_i\le H_i$. For an outside point $y$ count by mass $n_i(y)$ the neighbors in the whole heavy row or in the private light clique $C_i$, respectively.

Here is the accounting lemma we need. Choose $Q_i>0,\ \xi_i\ge\delta_i+\rho$ with
$$
                 F_i\le 2Q_i(\xi_i-\delta_i-\rho).               \tag{10}
$$
A point $y$ outside this row has credit $c_i(y)=n_i(y)-\xi_i$ if the difference is at least $Q_i$, and zero otherwise. Take any set $U$ of outside points. On outside points disjoint from $U$ take any graph of pairs of maximum degree in mass at most $b_0>0$, with each pair satisfying
$$
                n_i(y)+n_i(z)>2\xi_i+\max(b_0,2Q_i).            \tag{11}
$$
Then the integral of the credits from this row on $U$, **plus** the mass of those pairs, is at most $F_i$.

To prove it, use independent arrivals to $B_i$ with probabilities $t_y$, and put $s=\int t_y$. Counting the expected missing pairs in the enlargement by (1), using at most $s^2/2$ among arrivals, gives
$$
     F_i\ge\int t_y(n_i(y)-\delta_i-\rho)-s^2/2 .
$$
Set $t_y=1$ for points in $U$ with positive credit, and on endpoints of pairs take the incident mass divided by $\max(b_0,2Q_i)$. Use zero elsewhere. If the combined claim on the budget is $P$, these probabilities give $s\le P/Q_i$ and
$$
      \int t_y(n_i(y)-\xi_i)\ge P,
$$
strictly when pairs occur. Both assertions persist under common scaling of the probabilities and $P$. If $P>F_i>0$ and pairs occur, scale to $P'=F_i$. Now $s'\le 2(\xi_i-\delta_i-\rho)$ by (10), yielding $F_i>P'$, impossible. When there are no pairs, the same conclusion follows from [the row inequality](pair.md), or one can scale to any $P'$ satisfying $F_i<P'\le P$ if the inequality in (10) is strict, taking $P'$ sufficiently close to $F_i$. With $F_i=0$ adding just one point gives $n_i(y)\le\delta_i+\rho$ for every outside point, which also proves the claim.

### Choice of thresholds

Take $\tau\ge0.14$ with $2\tau\le G_0$, $g=B/(2\tau)$, and $b_0$ between $0.280$ and $2\sigma$. All three are fixed on the box. On heavy rows take
$$
      s_i=\sqrt{F_i/B},\qquad Q_i=\tau s_i,\qquad
      \xi_i=\delta_i+R+g s_i .
$$
If $B=0$ take $s_i=0$ throughout. Then $\sum_{\rm heavy}s_i^2\le1$. Zero $s_i$ is allowed by the $F_i=0$ argument, with no credits given. Otherwise (10) follows immediately.

On light rows choose $\chi\ge1/(2\sigma)-1$, with $\chi\ge1$, and put
$$
  y_0=1-\eta/\chi,\qquad h_i=\min(H_i,y_0d_i),\qquad
  Q_i=\sigma,\qquad \xi_i=R+\eta d_i+\chi h_i .
$$
In particular $\xi_i=R+\min(\chi d_i,\eta d_i+\chi H_i)$. Both expressions are at least $x_i-d_i+\rho+H_i/(2\sigma)$ by (3), using $H_i+x_i\le P d_i$ for the second. Thus (10) holds.

### Choosing prescribed points

Write $C(y)$ for the sum of credits received by $y$ from other rows. On a decreasing set of points, starting with all points, let $A_y$ be the mass of nonneighbors of $y$ still present in its own row, excluding itself. Remove any $y$ with $C(y)\ge A_y$ and charge its still present pairs to it. These removals affect only the accounting. If all points were removed, the single-point budget bound would give $\sum M_i\le\sum F_i$, impossible. Otherwise let $b=\max A_y$ at termination. Each remaining point has $C(y)< A_y\le b$.

* For $b>b_0$, prescribe one point $y$ with $A_y=b$. This must be in a heavy row by (3), since every light point has internal missing degree at most $x_i+l_i$. Use its own list of remaining nonneighbors of mass $b$. All other vertices in this list also have total credit below $b$.
* For $b\le b_0$, there is a remaining internal missing pair $y,z$ for which (11) fails in **every other row**. Otherwise assign each remaining pair to one such row and apply the accounting lemma at every target with the removed outside points as $U$. The earlier single payments and all remaining pairs then give $\sum M_i\le\sum F_i$. Prescribe this pair.

For either prescription of size $j=1,2$ require one representative from every heavy row and every light private clique, exempting the common row of a prescribed pair. They must form an independent set avoiding all prescribed points and their neighbors. This will give $k+1$ independent points. A required light index is affected if its pivot sees a prescribed point. For a single prescribed point at most one index is affected. A prescribed heavy pair exempts a heavy row and affects at most two light indices.

A prescribed light pair affects at most one required light index. Otherwise both endpoints are assigned light–light doubles. Keeping all other pivots, we must be unable to complete the pair from the one or two other support cliques. As in (5) of [the ranked proof](ranked.md), for some required light $i$ the two contacts sum to at least $1-a-\sqrt{R+a^2}$. This exceeds $2(R+\chi a+\sigma)$ for the parameters below, contradicting failure of (11). The same reasoning applies with one other light support. Thus we may use the following three cases, with $n$ an upper bound on the number of affected indices and $m$ the number of required heavy rows.

| Prescription | $j$ | $n$ | $m$ |
|---|---:|---:|---:|
| Pair in heavy row | 2 | 2 | $h-1$ |
| Pair in light row | 2 | 1 | $h$ |
| Single heavy point | 1 | 1 | $h$ |

## 5. Covering the ordinary light pivots

Use the available lists in each required heavy row and affected light clique. At a required light index that is not affected, called ordinary, keep its pivot unless some chosen heavy point is a trigger there. In that case use a replacement from its list avoiding the prescribed points, as in Section 5 of [the short-list proof](focused.md). We may discard some trigger weight on heavy lists to achieve this. We bound both the load and the amount discarded.

Write $a_*=\min(a,D)$, $H_*=\min(H,y_0a_*)$, and let $X_*$ be the maximum $h_i$ on an affected index, zero if none. For the prescription of size $j$ use
$$
 \begin{aligned}
 J_b&=1-(w+R)/2-j(R+\sigma),\\
 c&=1+(j+1)\eta-w/(2a),\quad e_*=j\chi-1/\lambda,\quad
 c_*=(c+e_* y_0)_+,\\
 J_i&=J_b-(c d_i+e_* h_i)_+,\qquad J_r=J_b-c_+ a_*,\\
 J&=\max(J_r-e_*H_*,J_b-c_* a_*).
 \end{aligned}
$$
Use the outward roundings in the program, including upper roundings of $c,e_*$ in $J_i$ and $c_*$, and check $e_*\ge0$. By (2), (3) and $x_i\le P d_i-h_i/\lambda$ we have
$$
  1-x_i-(m_i+\rho)/2-j(\xi_i+\sigma)\ge J_i\ge J>0.
$$
In fact the expression on the left is at least $J_b-c d_i-e_* h_i$ before rounding. Use ordinary loads $f_i=m_i/J_i$. The bounds in [the linear rule](linear.md) with these coefficients give
$$
 \begin{aligned}
 f_i&\le r_*=\min(w/J_b,W_0/J)\le1,\\
 \sum f_i&\le P_j=\min\left(W_0/J,\frac{W_0+e_*r_*H}{J_r},
                                         \frac{W_0+c_*r_*D}{J_b}\right).
 \end{aligned}                                                    \tag{12}
$$
Here $c_*a\le J_b$ gives $J_i\ge J_b(1-d_i/a)$. For the sum use $J_i f_i=m_i$.

Let $d$ be the sum of the affected deficits. We have $0\le d\le \min(na,D)$. For the ordinary rows the weighted sum $\sum d_i f_i$ is at most each of the lines
$$
 aP_j,\qquad r_*(D-d),\qquad
 \frac{\omega^2 a W_0+(1-\omega)^2 w(D-d)}{J}\quad(0\le\omega\le1).
                                                                    \tag{13}
$$
The last uses (5). Take only lines written $a'-b'd$ with $0\le b'\le1$. Raising ordinary loads by a total of at most $E_*$ raises the bounds on the sums in (12),(13) by at most $E_*,aE_*$ respectively.

For a prescribed pair, (11) fails at every ordinary index and $b_0\le2\sigma$. Thus their combined forbidden mass in $C_i$ is at most $2(\xi_i+\sigma)$. For a single prescribed point $y$, set $\Delta_i=(n_i(y)-\xi_i-\sigma)_+$ on ordinary indices. For a pair put $\Delta_i=0$. As in (10) of [the short-list proof](focused.md), a trigger subset of mass $t$ with remaining list union of mass $l$ satisfies
$$
                  t(J_i-l-\Delta_i)\le H_i .
$$
Indeed the original union has mass at most $l+j(\xi_i+\sigma)+\Delta_i$. Apply (1) to $C_i$ with the assigned set and the trigger subset, allowing all missing pairs between assigned points and triggers. It follows that $t-f_i l\le H_i/J_i + f_i\Delta_i$, also at most $m_i$.

For a stronger loss bound take any $J_L\ge J$ satisfying
$$
        c d'+e_*\min\big(y_0d',J_L w(1-d'/a)\big)\le J_b-J_L
                 \qquad(0\le d'\le a_*).                         \tag{14}
$$
If $H_i\ge J_L m_i$, use the trivial loss $m_i\le H_i/J_L$. Otherwise $h_i\le\min(y_0d_i,J_Lw(1-d_i/a))$, so $J_i\ge J_L$. By the fractional assignment lemma the trigger weights can be retained with total loss at most
$$
               m_*=\min\left(W_0,\ \frac{H-X_*}{J_L}
                                      +r_*\sum\Delta_i\right).
                                                                    \tag{15}
$$
Here $X_*$ subtracts at most the total $H_i$ on affected indices. The test for a proposed $J_L$ in (14) takes both endpoints and the intersection of the two affine functions inside the minimum, if interior. In the program it is enough to bound the first segment by $c_*$ times the smaller of $a_*$ and the upper bound for the intersection, and test the second expression at $a_*$. The basic choice $J_L=J$ always works by the direct argument $J_i\ge J$, without needing (14).

## 6. Sampling with different probabilities

Let $\ell_i$ be the mass on a required heavy list after the weight reductions in Section 5. Let $F=1-jR$ and suppose
$$
 \ell_i\ge D_1,\qquad \ell_i\ell_{i'}\ge D_2\ (i\ne i'),\qquad
 \sum(F-\ell_i)_+\le L_1 .
$$
Let $\ell_0$ bound each affected light list mass from below. If $m=1$ the condition on $D_2$ is unnecessary. The lists have positive mass in all accepted tests.

Take numbers $0<q,t\le1$. In (7) include each required heavy row with probability $t q_i$ where
$$
         q_i=\min(1,\max(q,qF/\ell_i)),\qquad
         \sum q_i\le p_h=\min(m,mq+L_1/F).
$$
Indeed $q_i-q\le(F-\ell_i)_+/F$ by separating the cases $\ell_i\le qF,\ qF<\ell_i<F,\ \ell_i\ge F$. This gives $q_i\ell_i\ge\min(\ell_i,qF)$. Include each ordinary light clique with probability $t$ times its load, including any increase, required to be at most one after multiplication. Include affected light cliques with probability one and omit exempt rows.

### An upper bound for the sampled cost

Write $Z$ for the expected crossing edge mass in (7), and define
$$
 \begin{aligned}
 D_0&=\min(na,D),\qquad L_2=t(p_h+P_j+E_*)+n,\\
 Q_0&=\big(a(P_j+E_*)+(1-q)M/G_0-u\big)_+,\\
 \Phi_n(c,b)&=\max_{0\le d\le D_0}\{(c+bd)_+^2-d^2/n\},\\
 \mathcal T&=M+RM/G_0+R(1-tqm)_+Q_0\\
 &\quad+\frac{R(L_2^2-t^2p_h^2/m-n)+
      \min_{a',b'}\Phi_n(t(a'+aE_*+(1-q)M/G_0-u),1-tb')}{2t}.
 \end{aligned}                                                     \tag{16}
$$
The minimum is over the lines of (13). We claim $Z/t\le\mathcal T$.

To prove this, in (7) write $l,b$ for the actual sum of probabilities and the expected deviation. The sum of the squares of the heavy probabilities is at least $t^2(\sum q_i)^2/m$. In bounding $l^2-\sum\pi_i^2$, increase $\sum q_i$ to $p_h$ in the resulting expression, which is nondecreasing in this sum. Each additional unit of the integer count of affected rows also only increases the bound. Thus the count term in (16) suffices. The term with $\sum\pi_i(1-\pi_i)\delta_i$ uses only positive deviations in the heavy rows, bounded in sum by $M/G_0$. We have $b\le tM/G_0\le1$, and $R L_2\le1/2$.

First suppose there is no exempt heavy row. Then, using any line of (13),
$$
            -b\le t(a'+aE_*+(1-q)M/G_0-u)+(1-tb')d .
$$
Indeed, reducing heavy weights from one to $q_i$ loses at most $(1-q)M/G_0$ in the weighted signed heavy sum before scaling. The squared terms for the affected rows alone give $\sum(\pi_i\delta_i)^2\ge d^2/n$. For $b\ge0$ we may discard $\rho(l-1)b+b^2/2-Gb_+$, which is nonpositive. For $b<0,\ l<1$ there are no affected indices. Then $-b\le tQ_0$, so the correction $R(1-tqm)_+Q_0$ suffices. This proves (16) in this case.

If a heavy row of cost $M_e$ is exempt, the internal cost after division by $t$ is at most $M-M_e$. The bound on $-b$ increases by at most $t q M_e/G_0$, since the omitted deviation is at most $M_e/G_0$. For a fixed $d$ use the smallest bound on $-b$ over (13) before squaring. The increase in the positive square divided by $2t$, together with any increase of the correction for $l<1$, is at most
$$
                (Q_0+D_0+M/G_0+R) M_e/G_0\le M_e .
$$
Here use the constant line of (13) for the upper bound on the argument in the square, and the checked inequality $Q_0+D_0+M/G_0+R<G_0$. Thus discarding the exemption cost is safe. The maximum of the minimum over lines in the argument is bounded by the minimum of the separate maxima in (16).

### Finding an independent choice

As in Section 5 of [the short-list proof](focused.md), sample each heavy list proportionally to its retained weights and each affected light list uniformly. For a trigger chosen in a heavy list, also draw a replacement for its ordinary pivot from its fractional assignment divided by its retained weight. Ignore any zero weights. Replacements are not needed for affected or exempt pivots. If several such samples occur for the same pivot, we need just one of them. All compulsory choices and all possible replacements from distinct required indices should avoid conflicts. No sampled point conflicts with an untriggered light pivot, since points of a light clique avoid all other pivots and the remaining heavy points have at most one light pivot in their support.

It suffices to have
$$
 \mathcal T < \min\left\{
    t\min(D_2,qF D_1,(qF)^2),\
    \ell_0\min(D_1,qF),\
    \ell_0^2/t
                       \right\}.                                \tag{17}
$$
Omit the first term when $m=1$ and the last when $n=1$. For justification, each edge between possible choices from distinct heavy rows $i,i'$ is weighted in $Z/t$ by $t q_i q_{i'}$. Its conflict contribution is at most its mass divided by $\ell_i\ell_{i'}$. For an ordinary replacement instead of a direct heavy choice, summing over its triggering points gives at most the ordinary load factor in place of the corresponding $q_i$, using $q_i\le1$ in this comparison. More explicitly, one may insert factors $q_i,q_{i'}$ in the numerator of each conflict probability and $q_i\ell_i,q_{i'}\ell_{i'}$ in the denominator. On a replacement side the retained weight cancels with the normalization of the flow, and the sum of the resulting assignments weighted by $q_i$ is at most the load. There is no conflict between a trigger and its own replacement. The argument against an affected list uses the factor $1$ in place of $t$ and against two affected lists uses $1/t$. Thus (17) gives expected conflicts less than one, as required.

## 7. The list bounds for (17)

In each test take $c_0\le X_*\le c_1$ in a closed subinterval of $[0,H_*]$. The upper bound on $m_*$ in (15) uses $X_*=c_0$, and lower bounds on affected lists use $c_1$.

### Prescribed pair

Put $F=1-2R$. The affected list bound and weight loss are
$$
 \ell_0=1-a_*-2(R+\eta a_*+\chi c_1+\sigma),\qquad
 m_*=\min(W_0,(H-c_0)/J_L).
$$
For a required heavy row $i$, failure of (11) gives list mass before reductions at least
$$
           U(s_i)-M_i/G_0,\qquad
 U(s)=F-2g s+B s^2-\max(b_0,2\tau s).                       \tag{18}
$$
Indeed its list has mass at least $1-\delta_i-2R-2g s_i-\max(b_0,2\tau s_i)$, and $-\delta_i=(F_i-M_i)/G\ge B s_i^2-M_i/G_0$. The function $U$ is nonincreasing on $[0,1]$ since $g\ge B$. Use $D_1=U(1)-M/G_0-m_*$. To bound a product, the two weights $s_i,s_{i'}$ have sum of squares at most one. Increase them to equality, order the larger first, and let it range over $[1/\sqrt2,1]$. On each subinterval $[l,v]$ take $a_1=U(v)$ and $a_2=U(\sqrt{1-l^2})$. A lower bound on the product is
$$
            (\min(a_1,a_2)-M/G_0-m_*)\max(a_1,a_2).
$$
This puts all the cost on the shorter list. Take the least of these bounds for $D_2$.

For the sum of list losses use the **individual** credit inequalities in addition to (18). At row $i$ the adjusted contacts beyond $\xi_i$ are each at most $\tau s_i$ plus the corresponding credit. Thus
$$
                L_1=2(\tau+g)\sqrt m+2b_0+M/G_0+m_*-B .
$$
Indeed the two total credits are at most $2b_0$, and the sum of $2(\tau+g)s_i-Bs_i^2$ on the required rows is at most $2(\tau+g)\sqrt m-B$ by Cauchy–Schwarz and monotonicity in $\sqrt{\sum s_i^2}\le1$. Each individual loss bound used here is nonnegative.

### Single prescribed point

Now $F=1-R$. Take $l\le b\le b'$ with $b_0\le b\le1+M/G_0$. Call a light index high if the prescribed point gets positive credit there. Classify the required light indices by whether the affected index is high (flag $a_0$) and whether some ordinary index is high (flag $a_1$). A nonexistent affected index has flag zero. With $j'=a_0+a_1$ we have $b\ge j'\sigma$. Use
$$
 \begin{aligned}
 h'&=b'-j'\sigma,\qquad f=
       \begin{cases} b'-a_1\sigma & a_0=1,\\
                       \sigma & a_0=0,\end{cases}\\
 U_1&=F-Pa_*-\chi c_1,\qquad \ell_0=\max(V,U_1-f),\\
 m_*&=\min(W_0,(H-c_0)/J_L+r_*a_1h'),\\
 z_0&=\max(l,F-g-\max(\tau,h')).
 \end{aligned}                                                    \tag{19}
$$
The affected list is the list of a remaining trigger and has mass at least $V$. Its contact mass is at most $\xi_i+f$. Among ordinary indices $\sum\Delta_i\le a_1 h'$. The heavy credits sum to at most $h'$. Every other heavy list has initial mass at least $z_0$. The first term follows since moving the point to that row cannot improve the chosen partition of $Y$, and the second follows from the credit bound. The point's own list starts with mass $b$. Thus use
$$
 D_1=l-m_*,\quad D_2=(l-m_*)z_0,\quad
 L_1=(F-l)_++(\tau+g)\sqrt{h-1}+h'+m_* .
$$
These estimates work also if some lists have mass above $F$.

When both flags are one, the lower bound on the heavy–affected product can be strengthened. If the actual credit at the affected index is $p'$, then $\sum\Delta_i\le b'-p'-\sigma$. Therefore the product before taking the additional cap $qF$ on the heavy list is at least
$$
       (l-(H-c_0)/J_L-r_*(b'-p'-\sigma))\,\max(V,U_1-p').
$$
Its minimum over $[\sigma,b'-\sigma]$ occurs at an endpoint or $U_1-V$ if interior, by concavity on either piece. Use the larger of this minimum and $D_1\ell_0$, still taking the minimum with $qF\ell_0$ in (17).

### Protecting the point's own list

For an ordinary index $i$, each trigger from the own list has an available replacement list of mass at least
$$
  U'-(1+2\eta)d_i-2\chi h_i,\qquad
  U'=1-2R-b'-
   \begin{cases} b'&a_1=1,\\ \sigma&a_1=0.\end{cases}
$$
Indeed both the trigger and the prescribed point remain in the accounting procedure, so both have credit at most $b'$. Raise the load of index $i$ to at least $\kappa m_i^*$, where $m_i^*$ is the mass of own-list triggers at $i$. Use $t\kappa\min(w,W_0)\le1$ and
$$
             E_*=(\kappa-1/J_b)_+\min(b',W_0)
$$
since $f_i\ge m_i/J_b$. As in [the protected-list argument](focused.md), first spread weight from these triggers uniformly on their options up to fraction one or $\kappa$ times the option mass, whichever is smaller. Augment this flow to a maximum one. Thus the total loss bound (15) is preserved.

Use $F_0\ge (1-\kappa(U'-(1+2\eta)a_*))_+$ with $F_0<1$ and put $d_0=U'-(1-F_0)/\kappa$. Then $d_0\ge(1+2\eta)a_*$. The loss from the own list is at most
$$
   F_0\min(b',W_0)
   +\frac{\kappa w(1+2\chi)}{y_0}
       \left(1-\sqrt{\frac{d_0}{a(1+2\chi)}}\right)_+^2(H-c_0).    \tag{20}
$$
To see this, at $i$ the loss beyond $F_0 m_i^*$ is at most
$$
        \kappa w(1-d_i/a)((1+2\eta)d_i+2\chi h_i-d_0)_+.
$$
It vanishes at $h_i=0$. After division by positive $h_i$, the expression is nondecreasing in $h_i$ by $d_0\ge(1+2\eta)a_*$. Use $h_i=y_0d_i$, so $1+2\eta+2\chi y_0=1+2\chi$. For $0<x\le a$ the maximum of $(1-x/a)(1-t/x)_+$ is $(1-\sqrt{t/a})_+^2$ for $t\ge0$. Sum, using $\sum_{\rm ordinary}h_i\le H-c_0$. This proves (20).

Write $o$ for $l$ less the smaller of (20) and $m_*$. Use
$$
 D_1=\min(o,z_0-m_*),\qquad
 D_2=\min(l(z_0-m_*),o(z_0-m_*+l-o)).
$$
Indeed if the own list retains mass $c\le l$, the loss elsewhere is at most $m_*-l+c$. Use concavity on $o\le c\le l$. For larger retained mass use $l(z_0-m_*)$, which is also a lower bound on a product of two other lists. The earlier improvement with two high flags remains valid since the total loss bound still holds.

### A separate bound for one short affected list

For a single point we also allow a different check with no raised loads. Keep the original heavy lists with their weight reductions. For conflicts between choices from the heavy lists, including ordinary replacements, use (7) with all heavy groups included and ordinary probabilities $f_i$. Write $Q$ for the smallest intercept of the lines in (13). The expected number of such conflicts is at most
$$
 \frac{1}{D_2}\left(
   M+RM/G_0+\frac{R((h+P_j)^2-h)+(Q-u)_+^2}{2}
              \right).                                           \tag{21}
$$
This is (16) with $q=t=1$ and the affected indices omitted. Test the remaining conflicts directly. The actual affected list $\mathcal A$ has mass $\ell\ge\ell_0$ and is a clique. Applying (1) to $\mathcal A\cup B_i$ for each heavy row gives
$$
                    e(\mathcal A,B_i)\le F_i+\ell(\rho+\delta_i).
$$
For an ordinary clique $C_i$ the cut to the entire affected clique has mass at most $R+a d_i$. Thus the expected additional conflicts are at most
$$
             \frac{1}{D_1}\left(\frac{B+RP_j+aQ}{\ell_0}+v+hR\right).
                                                                    \tag{22}
$$
If no index is affected, only (21) is needed. In the program this test is used for $l\ge1/2$ and the sum of (21) and (22) must be strictly below one. The second bound is nonnegative also if the index is absent, since $B\ge -v$ when $v<0$ and $\ell_0\le1$. For an actual affected index the nonnegativity already follows from the derivation. This explains the advantage for a short list when $B$ is much smaller than $M$.

## 8. Exact verification

The checks are self-contained apart from the prerequisites for (2) and (9). Run the following commands using standard Python with assertions enabled.

~~~text
python -B ranked.py
python -B deletion.py
python -B sharper.py
python -B curved.py
python -B joint.py
~~~

The last program uses integer operations with scale $S=600\,000\,000\,000$. All endpoint tests cover continuous intervals of real parameters. Auxiliary quantities rounded to the grid serve either as legal choices or as outward bounds. For clarity, the program names $G,A,W$ stand for $G_0,a,w$ here.

* The choices of $V$ in thousandths are 91 through $h=4$, then 95, 105, 122 and 144 at $h=5,6,7,8$, then 150 thereafter. Use $\sigma=0.174$ through $h=5$, and $0.191$ thereafter. Use the upward rounding of $1/(2\sigma)-1$ for $\chi$. In (10) take $\tau$ to be the maximum of $0.14$ and the upward rounding of $\sqrt{B/2}$. The code takes $b_0=2\sigma$ if $6\le h\le11$ and $B\le0.025$, and $0.280$ otherwise. These choices occur before the payment argument.
* Begin with $D_L$ in intervals of width $0.020$ on $[0,0.64]$, $z\in[-0.2,0.64+R]$. Tighten the bounds by Section 3 and bisect as needed. A failed upper estimate is never a reason to omit an interval. A box too large for the estimates goes to subdivision or a failed run. The search of $y$ in (8) uses 24, 64 or 192 closed subintervals. For $t=1/\beta$ the program encloses $t$ by its upward rounding and one unit below it in (8). The outside divisor $t-1$ in (9) uses the exact reciprocal $\beta/(1-\beta)$.
* The cap $y_0$ of Section 4 is rounded up for upper bounds on $h_i$ and the coefficients of Section 5. In (20), after using the exact $y_0$, use one unit below the rounded value for the denominator. The program tests (14) with 18 bisection steps to find any valid improvement. In the lines from (13) the intercept rounds up and the magnitude of the negative slope rounds down.
* The maximum defining $\Phi_n$ in (16) uses $b\ge0$. Test the endpoints and, for $1-nb^2>0$, the stationary point $nbc/(1-nb^2)$ if in the interval. In that case with $c<0$ the maximum is zero. This gives the function `penalty` after rescaling. It is safe to increase $c,b$ first by monotonicity.
* In (18) use intervals starting at $0.707<1/\sqrt2$ up to 1. Each successful test for a pair or point covers an interval of $X_*$, and for a point also an interval of $b$ with fixed flags. Further bisections use common endpoints. The grids for $q,t,\kappa$ serve only to find legal sampling choices. A strict upper estimate on expected conflicts below one is required, either by (17) or by (21) and (22).

The program visits 8,860 boxes including subdivisions and parents. It tests 53,317 intervals for pairs and 102,647 intervals for single points, accepting the protected-list estimate 3,466 times. The smallest positive slack among the integer sampling tests is at least $53841/S$. This refers to the last scalar comparisons, not to a uniform margin in all graph inequalities. These checks give the desired independent representatives and hence a contradiction, subject to the graph arguments above.

