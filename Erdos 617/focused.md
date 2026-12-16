# A proposed proof for all $r\ge 1500$

**Research draft, 15 December 2026.** Suppose an $r$-edge-coloring of $K_{r^2+1}$ has all $r$ independence numbers at most $r$. We derive a contradiction for $r\ge1500$. This is an extension of [the 3000 argument](uniform.md). The steps involving the graph and estimates need independent review. The numerical portion can be checked with three standard-library Python programs.

We use the line and pivot method of [Larmer](https://github.com/jacklarmer/erdos-617/blob/main/eight.md), and several ideas from the [series of cutoff arguments](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff-9825/Argument.md), especially row credits, fractional matchings, moving indices to a smaller exceptional set, and testing at more than one scale. We include the argument to specify the exact estimates used here.

## 1. The rows

Use [the full-clique reduction](peeling.md) and [its packing bound](full-lines.md). With redundant edges removed, there is a color graph induced on $kr+1$ vertices with independence number $k$, without a clique of order $r$, and with $k$ independent pivots. A vertex's support consists of the pivots in its closed neighborhood. The support has size one or two, and at most $r$ vertices have two. Vertices of support just $i$ form a private clique $C_i$ containing that pivot. We call the vertices of support size two doubles.

Put $\rho=1/r,\ R=1/1500,\ G=1-\rho$. Measure vertex counts in units of $r$, with mass denoted by $\mu$, and unordered pair counts in units of $r^2$. Throughout, $e(U)$ and $e(U,V)$ are **normalized** edge counts. Write $W(U)$ for the mass of missing pairs within $U$. For every set $U$ we have
$$
                 W(U)\ge G(\mu(U)-1).                         \tag{1}
$$
Indeed the other $r-1$ colors satisfy complementary Turán on every subset, so they supply at least $(r-1)(|U|-r)$ pairs. We will use other linear lower bounds from the same theorem below.

Let $d_i=1-\mu(C_i)$, in decreasing order. Then $d_i\ge\rho$, and the mass of doubles is $\rho+\sum_i d_i\le1$. By [the contact bound](contacts.md), $d_1+d_2>0.30$. By [the local theorem](local.md) we may assume $k>15$, since $6\cdot15^2\le1500$.

Start with the top nine pivots heavy, the remaining ones light. We have $d_{10}<0.70/8$. Fix one interval $a_0\le d_{10}\le a$ from [focused.py](focused.py), whose consecutive upper endpoints in thousandths are given by `BOUNDS`, starting at lower endpoint zero. Use $w=0.167$ if $a\le0.078$, and $w=0.18$ otherwise.

While a light index has more than mass $w$ of doubles with a heavy partner, make it heavy. Each move creates more than $w$ mass of new doubles internal to the heavy indices. Thus the number $g$ of moves is at most five. Put $h=9+g,\ p_0=gw$. On the final light indices we have
$$
             d_i\le a,\qquad D_L=\sum_{\mathrm{light}}d_i\le0.70-7a_0 .
$$
Take $A_L\le D_L\le A$ in one successive interval of length $0.05$ starting at zero, with the last one truncated. Choose $\sigma,\beta,V$ according to `settings` in the program. All sums indexed by $i$ in Sections 2 and 3 are over the final light indices.

### Assignments and lists

Assign each light–light double to a light support where it misses mass at most $a+\rho$ in the private clique. This is possible because the miss masses $p,q$ obey $(p-\rho)(q-\rho)\le d_i d_j$ by [the cut calculation](pair.md). Assign each heavy–light double to its light support $i$ if its miss mass there is at most $V$. Here $V\ge a+R$.

Use $X_i$ for the points assigned to $i$. The remaining heavy–light doubles at $i$ are triggers, with lists consisting of their nonneighbors in $C_i$. While some subset of these triggers has mass $t$ and union of lists of mass $l$ with $t>\beta l$, move one trigger with **smallest** list among all current triggers at $i$ into $X_i$. Call this an extra move. After termination let
* $x_i=\mu(X_i)$, and $l_i$ be the maximum of $V$ and all miss masses of members of $X_i$ in $C_i$,
* $m_i\le w$ be the remaining trigger mass at $i$, and $p_i\le\beta$ the maximum ratio $t/l$ over nonempty subsets of those triggers, or zero for no triggers.

By [the fractional assignment lemma](completion.md), $p_i$ is the least per-member load that permits giving each trigger a probability distribution on its list. Load means the sum of probabilities received by one private vertex.

## 2. Estimates on the light rows

For any mass $y$ of vertices outside $C_i$ each missing at most $v$ in that clique, (1) applied to the union gives
$$
                  y(1-v-y/2-\rho/2)\le Gd_i.                 \tag{2}
$$
For any $P(v)\ge1$ satisfying $P(v)(1-R-v-P(v)a/2)\ge1$, this forces $y\le P(v)d_i$. Otherwise use the first possible mass in $(P(v)d_i,P(v)d_i+\rho]$ in (2). Write $P=P(V)$.

If an extra move occurred, take a violating subset just before the last such move at $i$. Its union mass satisfies $V<l<w/\beta$, and all points assigned by that time and the last point moved have misses at most $l$, by the smallest-list rule. Apply (2) to a subset of the violating triggers of mass in $(\beta l,\beta l+\rho]$. It follows that
$$
                    \beta l(1-R-(1+\beta/2)l)<a .
$$
The left side is concave and at least $a$ at both $L$ and $w/\beta$, where $L$ is chosen by the program and $0<L\le w/\beta$. Thus $l<L$. Write $P_2=P(L)$. When $L>V$ interpolate $P(l)$ linearly between $P,P_2$. The defining inequality holds by concavity, since the slope is nonnegative. The violating subset and the previously assigned points together have mass $t+x_i-\rho$. Thus
$$
           x_i\le P(l)d_i-\beta l+\rho\le P d_i-\beta V+\rho, \tag{3}
$$
using $0\le(P_2-P)a\le\beta(L-V)$. Without an extra move we have $x_i\le P d_i$ directly from (2).

Put
$$
 H_i=Gd_i-x_i(1-l_i-x_i/2-\rho/2),\qquad
 x=(1+\eta)a .
$$
The program checks $1-\max(V,L)-x/2-R/2\ge2\sigma$, and chooses $\eta\ge P-1$ so that
$$
  0\le H_i\le (1+\eta)d_i-x_i,\qquad H_i\le d_i,\qquad x_i+H_i\le x . \tag{4}
$$
Indeed use (2) for the lower bound. If there is no extra move, then $x_i(V+x_i/2+\rho/2)\le (P-1)d_i$ by the defining inequality for $P$. Otherwise, (3) gives
$x_i/d_i\le X(l)/a$ with $X(l)=P(l)a-\beta l+R$, since $\beta V>R$. The program bounds $(X(l)/a)(l+X(l)/2+R/2)$ above by $\eta$, using 64 subintervals with $X$ taken at the left and $l$ at the right because $X$ is nonincreasing. This proves (4).

For the light row $C_i\cup X_i$, the mass of nonneighbors of any member in its own row, excluding itself, is at most
$$
                 b_{\max}=\max(x+V,P_2a+(1-\beta)L+R).
$$
Indeed use (3) if there was an extra move. Since $x+a+R\le\sigma$, only an assigned heavy–light double can have this mass above $\sigma$.

### A bound for the initial loads

Define $J_0=1-x-(w+R)/2$ and $V_0=V-R/\beta$, with $0<V_0\le V<J_0$. We claim
$$
 p_i\le m_i/J_0+(1/V_0-1/J_0)(P d_i-x_i).                  \tag{5}
$$
For a subset with masses $t,l$, set $y=P d_i-x_i\ge0$. If an extra move occurred, then $y\ge\beta V_0$, and $t/l\le\beta$ and $t/l\le m_i/V$ imply the claim by taking their convex combination with weights $1-V_0/J_0,V_0/J_0$. With no extra move the result follows directly if $l\ge J_0$ or $t\le y$. Otherwise use (1) on the clique with both assigned points and these triggers. For $F(v)=v(1-V-v/2-\rho/2)$ it gives
$$
    F(x_i+t)\le Gd_i+t(l-V),\qquad F(Pd_i)\ge Gd_i .
$$
Taking the difference gives $(t-y)(J_0-V)\le t(l-V)$ since $P d_i\le x$ and $t\le w$. Hence $t(J_0-l)\le y(J_0-V)$, proving (5) as $l\ge V$.

### The remaining graph

Let $Y$ consist of everything outside the light rows. Its mass is $h+z$, where
$$
       z=\rho+D_L-\sum x_i,\qquad -(P-1)A\le z\le\min(1,A+R).
$$
Every point of $Y$ sees at most one light pivot, and these neighbors of the light pivots are precisely the remaining triggers. Counting doubles gives $\sum m_i\le1-p_0+z-D_L$. By (4) and $P-1\le\eta$, each of $\sum H_i,\sum(Pd_i-x_i)$ is at most $\eta D_L+z$.

Use any certified interval $u\le z\le v$, and put
$$
 \begin{aligned}
 A_-&=\max(A_L,0,u-R,-v/(P-1)),& A_+&=\min(A,1-p_0+v),\\
 W_0&=1-p_0+v-A_-,& H&=\eta A_++v .
 \end{aligned}
$$
Then $A_-\le D_L\le A_+$, $\sum m_i\le W_0$, $\sum H_i,\sum(Pd_i-x_i)\le H$. Empty intervals may be skipped. By (5),
$$
 \sum p_i\le p=\min(W_0/V,W_0/J_0+(1/V_0-1/J_0)H),\qquad
 \sum d_i p_i\le q=\min(ap,\beta A_+).                       \tag{6}
$$

## 3. A low-cost partition of $Y$

Write
$$
 D=e(Y)-Gh/2-(1-\rho/2)z,\qquad
 \mathcal R(b)=\sum b_i e(C_i,Y)+\sum_{i<j}b_i b_j e(C_i,C_j).
$$
By [random completion](completion.md), we can add edges of mass $E$ to $Y$ to obtain a graph $J'$ of independence number at most $h$. To recall the construction, draw independently one representative for each trigger according to its distribution at load $p_i$. Add edges from the trigger to all neighbors of that representative in $Y$, and between triggers at different indices whose representatives are adjacent. Every independent set extends by keeping the original light pivots when possible and using one drawn representative per other light index. Take a realization with cost at most the expectation.

There is a saving over the immediate bound $E\le\mathcal R((p_i))$. For $p_i>0$ take a subset attaining the maximum ratio at $i$, with list union $U_i$ of mass $l\ge V$ and trigger mass $y=p_i l$. Its edges to $C_i\setminus U_i$ contribute $p_i y(1-d_i-l)$ to $\mathcal R((p_i))$. Only **other** triggers can draw representatives there, so their contribution to the expected number of additions in this directed count is at most $y(m_i-y)$. We may take all these savings simultaneously, since we count separately by the private clique from which a representative is drawn. The whole trigger set gives $p_i(1-d_i)\ge m_i$. Therefore
$$
 E\le\mathcal R((p_i))-V\sum p_i(p_i(1-d_i)-m_i)
     \le\mathcal R((p_i))-C(q'-q_0)_+^2,                    \tag{7}
$$
where $a_+=\max(a,0)$ for any scalar $a$, and
$$
 q'=\sum d_i p_i,\qquad q_0=\min(q,\min(aW_0,wA_+)/(1-a)),\qquad
 C=V(1-a)/(a A_+).
$$
For the last inequality put $u_i=p_i-m_i/(1-d_i)\ge0$. The saving is at least $V(1-a)\sum u_i^2$, and $\sum d_i u_i\ge(q'-q_0)_+$, $\sum d_i^2\le a A_+$. Use Cauchy–Schwarz. If $A_+=0$ set $C=q_0=0$.

### Sampling whole groups

For disjoint groups of masses $1+\delta_i$, internal missing masses $M_i$, and inclusion probabilities $\pi_i$ chosen independently, let $Z$ be the expected crossing edge mass between included groups. Write $l=\sum\pi_i,\ b=\sum\pi_i\delta_i$ with all sums now over the groups. We have
$$
 \begin{aligned}
 Z\le{}&\sum\pi_i M_i+
 \rho\left[\binom l2+(l-1)b+\sum\pi_i(1-\pi_i)(1/2+\delta_i)\right]\\
 &+\tfrac12(b^2-\sum(\pi_i\delta_i)^2)-G b_+ .              \tag{8}
 \end{aligned}
$$
Indeed for a union of $c$ groups of mass $c+d$ the other colors each have at least $r[\binom c2+(c-1)d+d_+]$ edges before normalization, using the two linear bounds on the balanced union of $r$ cliques. Subtracting these from all pairs bounds the edge mass in the selected color by
$$
      Gc/2+(1-\rho/2)d+\rho[\tbinom c2+(c-1)d]+d^2/2-Gd_+ .
$$
Subtract the internal edges and take expectations, using independence for second moments and $\mathbb E d_+\ge b_+$. This gives (8). If $1\le l\le1/(2\rho)$, $b\le1$, the sum
$\rho(l-1)b+b^2/2-G b_+$ is at most $(-b)_+^2/2$.

### Bounds on the added edges and partition

Partition $Y$ into any $h$ parts, with mass deviations $\delta_i$ and total internal missing mass $M_0$ in the original graph. Their crossing edge mass is
$D+M_0-\frac12\sum\delta_i^2$. Include these parts with probability $s$, and the light private cliques with probabilities $t p_i$, where $1/h\le s\le1,\ 1\le t\le1/\beta$. Equation (8) has left side at least
$$
 s^2(D+M_0-\tfrac12\sum\delta_i^2)+st\mathcal R((p_i)),
$$
since $t\ge s$. On the right, the term $-s^2\sum\delta_i^2/2$ cancels, the sum with factors $\pi_i(1-\pi_i)$ is at most $l/2+s(1-s)z_+$, and $b=sz-tq'$. Using (7) gives
$$
 \begin{aligned}
 sD+tE&\le(1-s)M_0+K(t,s),\\
 K(t,s)&=\frac{R(sh+tp)^2}{2s}+R(1-s)v_+
       +\max_{0\le y\le q}\left\{\frac{(ty-su)_+^2}{2s}-tC(y-q_0)_+^2\right\}. \tag{9}
 \end{aligned}
$$
Here the program checks $R(sh+tp)\le1/2$. Write $K_t=K(t,1)$. At $t=1$ we may subtract
$$
              (u-q)_+[1-R(h+p)-v_+/2]_+
$$
from $K_1$. Indeed if $u>q$ then $b\ge u-q>0$ and the terms in (8) just estimated by zero are at most $-b(1-\rho l-b/2)$. Using the edge bound on all of $Y$ without sampling gives
$$
 D\le K_0=R\tbinom h2-(1-hR)u_++\max(u^2,v^2)/2 .
$$
Quadratic Turán on $J'$ gives $X=D+E\ge0$. Thus from (9) and interpolation,
$$
       X\le U=\min(K_1,(1-\beta)K_0+\beta K_{1/\beta}),\qquad
       E\le\frac{\beta K_{1/\beta}}{1-\beta}.
$$
Discard the interval if $U<0$.

Now use the partition of $J'$ minimizing the internal missing mass $M'$, allowing empty parts. By [the deletion lemma](deletion.md), $M'\le X$. In every partition of auxiliary cost at most $X$, its original cost is at most $X+E\le K_2$ since $\beta\le1/2$. By (1) its positive deviations sum to at most $K_2/G$, and the signed sum is $z$. Thus each part has mass at least $q_{\min}=1+u-K_2/(1-R)$.

We may use $M'\le\theta X$ with $\theta=1$ or, if $q_{\min}>0$, any [certified pair](deletion.py) $(U_*,\theta)$ with $U\le U_*q_{\min}^2$. The original cost $M_0$ of this partition is at most $\theta X+E$. Furthermore use (9) with $t=1/\beta$ and $E\ge M_0-\theta X$. Rearrangement yields
$$
 (t-1)M_0\le K(t,s)+(t\theta-s(1+\theta))X .
$$
Consequently $Y$ has a partition in the original graph with total internal missing mass at most
$$
 M=\min\left(K_2,\theta U+\frac{\beta K_{1/\beta}}{1-\beta},
       \min_s\frac{K(1/\beta,s)+(\theta/\beta-s(1+\theta))_+U}{1/\beta-1}\right)
$$
using the values of $s$ in the program. Set $B=M-\min((1-R)u,u)$, and discard the interval if $B<0$ by (1).

## 4. Accounting for missing pairs

Partition $Y$ into $h$ heavy rows minimizing the total internal missing mass in the original graph. The cost is at most $M$. These rows need not contain the original heavy private cliques. Together with the light rows $C_i\cup X_i$, they partition all $kr+1$ points.

For a heavy row $B_i$ of mass $1+\delta_i$, put
$$
       \gamma_i=R+\frac{W(B_i)-G\delta_i}{2\sigma},\qquad
       \gamma=R+B/(2\sigma).
$$
Each $W(B_i)-G\delta_i\ge0$ by (1), and these quantities sum to at most $B$. Thus $\gamma_i\le\gamma$. A point $y$ outside this row gets credit $n_i(y)-\delta_i-\gamma_i$ whenever the expression is at least $\sigma$, using contact mass $n_i(y)$ into the entire heavy row.

For a light row use contact mass $n_i(y)$ into $C_i$ alone. Choose $\chi\ge1/(2\sigma)-1\ge1$, and put
$$
 \xi_i=R+\min(\chi a,x-a+\chi H_i),\qquad
 \xi=R+\chi a .
$$
Give an outside point credit $n_i(y)-\xi_i$ whenever this is at least $\sigma$. All other credits are zero.

In every row the internal missing mass is at least $G$ times the deviation plus $\rho$ times the sum of credits given by the row. This is [the row inequality](pair.md) with $Q=\sigma$. For a heavy row the hypothesis holds directly. For a light row the missing mass minus $G$ times the deviation is at most $H_i$. We have
$$
             x_i-d_i+\rho+H_i/(2\sigma)\le\xi_i .
$$
For the first term of the minimum use $H_i\le d_i-2\sigma x_i$ by Section 2. For the second use $x_i+H_i-d_i\le\eta d_i\le x-a$ from (4).

Let $C(y)$ be the total credit received by $y$. Begin with the set $P_*$ of all vertices. For $y\in P_*$ let $A_y(P_*)$ count by mass its nonneighbors in its own row still in $P_*$, excluding itself. Whenever $C(y)\ge A_y(P_*)$, charge these missing pairs to $y$ and remove $y$ from $P_*$. This removal affects only the accounting. We continue to use the original rows and lists.

If this procedure removes every point, the total internal missing mass is at most $\rho\sum_y C(y)$. The row inequalities give at least $G\rho$ more, since the deviations sum to $\rho$. This is a contradiction. Otherwise put
$$
                      b=\max_{y\in P_*} A_y(P_*).
$$
At termination $C(y)<A_y(P_*)\le b$ on $P_*$, so $b>0$. If $b\le\sigma$, both endpoints of any remaining internal missing pair have zero credit. Prescribe these two points. If $b>\sigma$, prescribe one point attaining the maximum. The rest of the argument extends either prescribed set to $k+1$ independent vertices, giving the final contradiction.

## 5. Extending the prescribed points

Let $j\in\{1,2\}$ be their number. Require one representative from each heavy row and each light private clique, exempting the common row of the prescribed pair for $j=2$. Lists must avoid the prescribed points and their neighbors. If the single prescribed point is heavy, restrict its own heavy list to $P_*$. This leaves mass $b$.

A required light pivot adjacent to one of the prescribed points is affected. At most $j$ are affected. Indeed a heavy-row point sees at most one light pivot, and for a pair in a light row the common light pivot is exempt. For a single prescribed light point we have $b>\sigma$, hence it is an assigned heavy–light double by Section 2. In each case the prescribed points are outside the required private cliques. At each affected pivot we sample directly from the allowed list in $C_i$. At any other required light pivot, called ordinary, keep the pivot unless a heavy representative triggers its replacement. A replacement must belong to the triggering list and avoid the prescribed set.

### Controlling the loss of weight on ordinary rows

Write
$$
 h_i=\min(H_i,H_*),\qquad H_*=\min(H,(\chi a-(x-a))/\chi).
$$
Use an upper rounding of the second cap. Thus $\xi_i\le R+x-a+\chi h_i$ and $\xi_i\le\xi$. Set
$$
 \begin{aligned}
 J_r&=1-x-(w+R)/2-j(R+\sigma+x-a),& c_1&=j\chi-1,\\
 J_i&=J_r-c_1 h_i,& J&=J_r-c_1 H_* .
 \end{aligned}
$$
We have $J_i\ge J\ge w>0$ and $c_1\ge0$. Since $x_i\le x-H_i$,
$$
             1-x_i-(m_i+\rho)/2-j(\xi_i+\sigma)\ge J_i .
$$
The prescribed points block at most $j(\xi_i+\sigma)+\Delta_i$ mass of $C_i$ on ordinary rows, where $\Delta_i=0$ for a pair. For a single point $y$, take $\Delta_i=(n_i(y)-\xi_i-\sigma)_+$. If any $\Delta_i$ is positive then the credits from these rows are at least $\sigma+\sum\Delta_i$, so $\sum\Delta_i\le b-\sigma$.

Give ordinary row $i$ a per-member load $f_i=m_i/J_i$. This allows distributions for triggers with loss of at most
$$
                         (H_i+m_i\Delta_i)/J_i              \tag{10}
$$
of trigger mass. Indeed let any subset of the triggers have mass $t>0$ and remaining list union of mass $l$. Its original union has mass at most $l+j(\xi_i+\sigma)+\Delta_i$. Apply (1) to $C_i$ with $X_i$ and these triggers, as in (5) of [the completion lemma](completion.md). This gives
$$
 t(J_i-l-\Delta_i)\le H_i,\qquad t\le f_i l+(H_i+m_i\Delta_i)/J_i.
$$
The latter is precisely the condition for the claim by max-flow. Only triggers occurring on required heavy lists are needed. Each trigger is in at most one such list. We can keep weights between zero and one on those points, losing in total at most the sum of these losses. Loss per index is also at most $m_i$.

Let $X$ be the largest $h_i$ on an affected row, or zero if none. Put
$$
        m(X)=\min(W_0,(H-X)/J),\qquad m_*=m(0),\quad r_*=w/J .
$$
Then the total loss over heavy lists is at most $m(X)$ for a pair and at most $m(X)+r_*(b-\sigma)$ for a single point.

### Load sums and energy

For ordinary indices write
$$
 \begin{aligned}
  e_*&=wH c_1/(J_r J),\\
  P_j&=\min(W_0/J,W_0/J_r+e_*),\\
  Q_j&=\min\left(aP_j,\ w(A_+-ja)_+/J,\ w(A_+-ja)_+/J_r+a e_*\right).
 \end{aligned}
$$
We have $\sum_{\rm ord} f_i\le P_j$ since $1/J_i=1/J_r+c_1 h_i/(J_rJ_i)$. If the sum of affected deficits is $D_a\le ja$, the bound on $\sum_{\rm ord}d_i f_i$ is $Q_j$ with $ja$ replaced by $D_a$. This follows from $d_i\le a,\ m_i\le w$ and the same reciprocal identity. In particular, for $0<t\le1$,
$$
       t\sum_{\rm ord}d_i f_i+D_a\le t Q_j+ja,
$$
since increasing $D_a$ to $ja$ loses at most $w/J\le1$ per unit in the bound before multiplication by $t$.

Occasionally we raise some ordinary loads, with the total increase at most $e$, and still require the resulting $t f_i\le1$. In that case add $e$ to the sum bound and $ae$ to the weighted sum bound. In all other uses $e=0$. The letter $t$ now denotes an extension sampling probability.

Include each heavy row independently with probability $t$, each ordinary private clique with probability $t f_i$, and each affected private clique with probability one. Exempt light indices are omitted. From (8) with $ht\ge1,\ R(h+P_j+e+j)\le1/2$, the expected crossing edge mass $Z$ satisfies
$$
       Z/t\le T_j(t,e)=M+
       \frac{R[t(h+P_j+e)+j]^2+[t(Q_j+ae-u)+ja]_+^2}{2t}+R v_+. \tag{11}
$$
Indeed in (8) we have $l\le t(h+P_j+e)+j,\ -b\le t(Q_j+ae-u)+ja$ for its signed deviation variable, and the sum in the bracket is at most $l/2+t(1-t)z_+$. The internal missing masses contribute at most $tM$.

Let $D_2$ be a lower bound on products of masses of two distinct required heavy lists, $D_1$ a lower bound on every required heavy list mass, and $l_0$ a lower bound on each affected light list mass, after all weight losses. We need
$$
                \min(tD_2,D_1l_0)> T_j(t,e),\qquad
          l_0^2/t>T_j(t,e)\quad\text{if two are affected}.  \tag{12}
$$
In fact, take independent samples from the heavy lists proportional to retained weights and uniformly from affected lists. At each chosen trigger sample from its fractional assignment divided by its retained weight, skipping indices already handled or exempt. Check all conflicts, ignoring those between alternatives for the same pivot. If several heavy choices trigger one pivot, any one of its samples can serve.

As in [the extension lemma](completion.md), an edge between choices from two distinct heavy lists costs at most $\rho^2/D_2$ in expected conflicts. This applies to their replacements too, with a factor $f_i$ for each replacement after summing over triggers. The retained weight in the sampling probability cancels the division just described. There is no conflict between a trigger and its own sample. An affected choice against a heavy choice or replacement uses $\rho^2/(D_1l_0)$ with the same load rule. Two affected choices use $\rho^2/l_0^2$. In $Z/t$ the corresponding normalized edge counts have these load factors and multipliers $t,1,1/t$, respectively. Thus (12) and (11) give expected conflicts strictly below one. Some sample yields the desired independent set.

## 6. The product tests

### Two prescribed vertices

Each of the two points has zero credit. In each required heavy row the list has mass at least $F-\epsilon_i$, where
$$
 \begin{aligned}
 F&=1-2R-2\sigma,\\
 \epsilon_i&=\delta_i+\frac{W(B_i)-G\delta_i}{\sigma}\\
            &=W(B_i)/G+(1/\sigma-1/G)(W(B_i)-G\delta_i)\ge0 .
 \end{aligned}
$$
This follows by adding the two contact bounds from Section 4 and subtracting from the mass $1+\delta_i$. The reductions sum to at most $M/(1-R)+(1/\sigma-1)B$. Including weight losses, write
$$
 D_1=F-M/(1-R)-(1/\sigma-1)B-m(X),\qquad
 l_0=1-a-2(R+x-a+\chi X+\sigma).
$$
The latter holds on all affected light cliques by zero credit. In a product one can put the total heavy loss on a single list, giving $D_2=D_1F$. With $t=l_0/F$, (12) reduces to
$$
                           D_1 l_0>T_2(t,0).
$$
Test $X=0,H_*$ and $H-W_0 J$ if interior. On each intervening interval $D_1$ is nondecreasing affine and $l_0$ decreasing affine, so the product is concave. The threshold (11) is convex in positive $t$, by the perspective of the functions $x^2,x_+^2$, or by differentiation. This proves the inequality throughout.

### One heavy prescribed vertex

We have $b>\sigma$. The restricted own list has mass $b$. Each other heavy list has mass at least
$$
                         y=\max(b,1-\gamma-b).
$$
The first bound holds because moving the prescribed vertex to that row cannot improve the minimizing partition, and the second follows from $C(y')<b$ for the prescribed point $y'$. If a light pivot is affected, its trigger list has mass at least $V$. Write $U_1=1-x-R-\chi X$, and let $f$ be the larger of $\sigma$ and the credit received from that light clique. Then $\sigma\le f\le b$, the affected list has mass at least $U_1-f$, and $\sum\Delta_i\le b-f$ on ordinary rows. For the last assertion use the credit received there if $f>\sigma$, and the general estimate if $f=\sigma$.

One can put the total weight loss on the shorter of two heavy lists. Thus we may use
$$
 D_2=(b-m_*-r_*(b-\sigma))y,\qquad
 D_1l_0=(b-m(X)-r_*(b-f))\max(V,U_1-f).
$$
These expressions are lower bounds on the relevant products. On $\sigma\le b\le0.55$ the second product is bounded below by the smaller of
$$
     (b-m(X)-r_*(b-\sigma))(U_1-\sigma),
                  \qquad (b-m(X))(U_1-b).                  \tag{13}
$$
In fact $U_1-V\ge0.55$ and the product is concave in $f$ there. Test the same corners of $X$ as for a pair and the endpoints in $b$, since both expressions in (13) are separately concave on each resulting rectangle. For $D_2$, also test $b=(1-\gamma)/2$ if in the interval. Up to that point the product is concave, and after it the product is nondecreasing since $r_*\le1$.

For $b\ge0.55$, test $b=0.55$ and the additional product
$$
                         (U_1-V-m(X))V.
$$
Indeed $D_2$ is nondecreasing there. For $f\le U_1-V$ the endpoint tests are $f=\sigma$ and $f=\min(b,U_1-V)$. The former is nondecreasing in $b$, and the latter gives a concave product up to $b=U_1-V$ followed by a nondecreasing one. For larger $f$ the light factor stays at $V$, and the heavy factor is nondecreasing in $f$. The extra product is piecewise affine in $X$. These tests allow a common $t$ on each interval.

### Protecting the shortest heavy list

On a short interval $l\le b\le u'$ within $[\sigma,0.39]$ we can improve (13) when the general test fails. Restricting to $P_*$ on the own list ensures every member there also has credit less than $b$. At an ordinary pivot $i$, each trigger in the own list therefore has at least
$$
                     U'=1-a-2\xi-2u'
$$
options in $C_i$ after avoiding the prescribed point. This follows by subtracting the contact bounds for **both** vertices. Use this test only for $U'>0$.

If the trigger mass from the own list at $i$ is $m_i^*$, raise $f_i$ to $\max(f_i,\kappa m_i^*)$ for some $\kappa>0$ with $t\kappa w\le1$. This costs total increase at most
$$
                    e=(\kappa-1/J_r)_+\min(u',W_0),
$$
since $f_i\ge m_i/J_r$ and $\sum m_i^*\le b$. Retain at least fraction $\min(1,\kappa U')$ on every such trigger by first spreading that much weight uniformly over its options. Then augment the flow to a maximum one. Paths can be taken simple, so they never reduce any source arc. The old total loss bound still holds since no capacity was decreased.

Thus the own retained mass is at least $o=l\min(1,\kappa U')$. Write
$$
 y_0=\max((1-\gamma)/2,1-\gamma-u'),\qquad
 L_0=m_*+r_*(u'-\sigma),\qquad d=y_0-L_0.
$$
The program requires $y_0\ge l,\ d>0$. For (12) use
$$
 D_2=\min(l d,o(d+l-o)),\qquad D_1l_0=\min(o,d)(1-a-\xi-u').
$$
Indeed if the retained own mass is $a'\in[o,l]$, a loss of at least $l-a'$ has occurred there. Every other list retains at least $d+l-a'$, giving a concave product with minimum at the endpoints. For own mass at least $l$ the product is at least $l d$. Two other lists have product at least $y_0 d$ by combining losses. This proves the bounds.

### One light prescribed vertex

Here $\sigma<b\le b_{\max}$. The only affected light clique is the point's own private clique. It has at least $b-x$ options since at most $x$ of the internal nonneighbors are outside it. All heavy lists initially have mass at least $y=1-\gamma-b$. Hence use
$$
          D_1=y-m_*-r_*(b-\sigma),\qquad D_2=D_1 y,\qquad l_0=b-x.
$$
It suffices to test the endpoints at a common $t$ since $D_1y$ is nonincreasing when positive, and $D_1l_0$ is concave. This finishes the extension tests.

## 7. Arithmetic certificate

Run these checks with standard Python 3 in this directory.

```text
python -B contacts.py
python -B deletion.py
python -B focused.py
```

The third program imports the table from the second. Run the second to check those entries. The arithmetic uses integers. The scale in [focused.py](focused.py) is $S=600{,}000{,}000{,}000$. Bounds for $z$ use successive closed intervals of width at most $1/2000$. Parameters $P,P_2,L$ proposed with integer square roots are checked directly against the defining inequalities. Upper estimates round upward and lower estimates downward. In particular, $x$ is rounded up in all uses, $\chi$ and $\chi a$ are rounded up, and $J_r,J$ may be rounded down in their definitions.

The maximum in (9) can be evaluated on $[q_0,q]$ since the value at $q_0$ dominates the earlier interval. For $X_0=(tq_0-su)_+$ and $d=2sC-t>0$, an upper bound for the expression at $y=q_0+l$ is $(X_0+t l)^2/(2s)-t C l^2$. Its maximum on the line is $X_0^2 C/d$. Use this if $0\le X_0\le d(q-q_0)$. Otherwise the maximum of the original expression occurs at an endpoint. Indeed when $d>0$ and $X_0>d(q-q_0)$ the expression is increasing. For $d\le0$ it is nonincreasing while $ty\le su$ and then convex. In this evaluation round $t=1/\beta$ upward and reduce $C$ so that the subtracted coefficient $t C$ does not increase. In the outside factor $1/(t-1)$ use the exact $\beta/(1-\beta)$.

For the piecewise tests of Section 6 round $H-W_0J$ upward for the light discounts but use the loss $W_0$ at that corner. The light lower bound for the pair is within eight units of its affine value there, since $\chi\le2$ and the argument was rounded by at most one unit. Enclose the corresponding $t$ on both sides in (11), using the lower endpoint for its denominator. At the switching point $(1-\gamma)/2$ use lower rounding in both factors of the heavy product, whose first factor is nondecreasing. In the protected-list calculation, lowering $o$ is valid because it merely permits a larger interval of possible retained masses.

The run covers 630 choices of the initial intervals and promotion count, 283,177 intervals for $z$, and 67,004 extension tests of each type after the immediate exclusions. The protected-list calculation is used in 31,648 short intervals. All required final products have a strictly positive margin, at least $146786/S$ in this run. These are scalar checks. A full review must also check the graph arguments in this note and its dependencies.

