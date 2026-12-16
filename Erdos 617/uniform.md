# A proposed uniform bound for Erdős 617

**Research draft, 15 December 2026.** The following argument aims to prove the conjecture for every integer $r\ge3{,}000$. The proofs below and in the linked local notes require independent review. The three arithmetic certificates here can be run with a standard Python interpreter. They check finite inequalities, leaving the graph-theoretic implications to the reader.

The starting point is the line and pivot method of [Larmer](https://github.com/jacklarmer/erdos-617/blob/main/eight.md). We use the row credits, fractional matching, growth of an exceptional set, and evaluations at different scales developed in the series of cutoff proofs summarized in [Sneiderman's argument for 9,825](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff-9825/Argument.md). The changes here include moving small-list triggers until a fractional assignment is possible, constructing an ordinary auxiliary graph, bounding its minimum partition cost by a product argument and a recursive deletion estimate, and sampling heavy rows with reduced probability in the final extension test. No external large-order assertion is used as a black box.

## 1. Setup

Suppose there is a coloring of $K_{r^2+1}$ in $r$ colors for which the graph of each color has independence number at most $r$. Write $\rho=1/r$, $R=1/3000$, and $G=1-\rho$. All vertex masses are divided by $r$, all edge masses by $r^2$. Let $W(B)$ denote the mass of unordered pairs inside $B$ absent from a selected color. For any $B$ we have
$$
                    W(B)\ge G(\mu(B)-1),                 \tag{1}
$$
where $\mu$ is vertex mass. The ordinary complementary Turán bound in each of the other colors gives this and the stronger edge bound used in Section 4.

Apply [the reduction removing full cliques](peeling.md), including [its packing lemma](full-lines.md). It allows removing edges without giving any color a larger independence number than $r$. We obtain an induced graph in a selected color on $kr+1$ vertices, with independence number $k$, no clique of size $r$, and $k$ independent pivots. The support of a point is the set of pivots in its closed neighborhood. The points of support just $i$ form a private clique $C_i$, including pivot $i$. All other points, called doubles, have support size two. There are at most $r$ doubles. Write $d_i=1-\mu(C_i)$, so $d_i\ge\rho$ and $\sum_i d_i<1$. In decreasing order, [the contact estimate](contacts.md) gives $d_1+d_2>0.30$.

We may assume $k>17$ by [the local theorem](local.md), since $6\cdot17^2<3000$ and the local argument uses only the edge bounds and disjointness of the colors. Initially take the largest $N$ deficits as heavy indices. The choice of $N$ and bounds on the remaining light indices are as follows.

* If $d_{12}\le0.065$, take $N=11$. Use the interval $a_0\le d_{12}\le a$ from [uniform.py](uniform.py). The first column through the penultimate row gives consecutive upper endpoints in thousandths, starting with lower endpoint zero. Here $d_i\le a$ on light indices and $D_L=\sum_{\rm light}d_i\le A=0.70-9a_0$.
* Otherwise take $N=12$ and $a=A=0.05$, the last row. Now $D_L<0.70-10\cdot0.065$, giving both bounds.

Use $w$ from the second column in thousandths. While any light pivot is on more than mass $w$ of doubles with a heavy partner, make it heavy. Each move makes more than $w$ mass of previously noninternal doubles internal to the heavy indices. Thus the number $g$ of moves satisfies $gw<1$. There are now $h=N+g$ heavy indices. Put $p_0=gw$, a lower bound on the mass of internal doubles. The light deficit estimates persist.

Fix the parameters $(\sigma,\beta,\tau)$ from the arithmetic certificate, indexed by the original deficit interval and $g$. In what follows, all numerical inequalities about parameters are required for the corresponding case only. Section 8 explains the check.

## 2. Enlarging the light cliques

Set $V=\max(0.04,a+R)$. Assign each light–light double to a light support where it misses mass at most $V$ of the private clique. Indeed if the two misses are $p,q$, then $(p-\rho)(q-\rho)\le d_i d_j$ by the calculation in [pair.md](pair.md). Also assign each heavy–light double to its light support if its miss mass there is at most $V$. Use $X_i$ for all points assigned to $i$. The still unassigned heavy–light doubles at $i$ form its trigger set.

We next control how often a member of $C_i$ might be needed as a replacement. Each trigger has a list of nonneighbors in $C_i$. As long as some subset of triggers of mass $t$ has union of lists of mass $l$ with $t>\beta l$, move a trigger with **smallest** list among all current triggers to $X_i$. The process is finite. At termination the max-flow argument of [completion.md](completion.md) gives a probability distribution on the list of each remaining trigger, with total load at any member at most $\beta$.

Write $x_i=\mu(X_i)$ at this termination, $m_i\le w$ for the remaining trigger mass, and $l_i$ for the maximum of $V$ and all misses of points in $X_i$. We record the bounds
$$
 x_i\le P d_i,\quad
 H_i:=G d_i-x_i(1-l_i-x_i/2-\rho/2)\ge0,\qquad
 H_i\le d_i-x_i+\eta d_i.                                  \tag{2}
$$
In particular $x_i+H_i\le x=(1+\eta)a$, and $H_i\le d_i\le a$ by the positive factor in (3) for $t=x_i$. Use upward rounding for $x$. The constants are given below.

For any set of points outside $C_i$ of mass $t$, all missing at most $v$ in $C_i$, (1) on their union with $C_i$ gives
$$
                     t(1-v-t/2-\rho/2)\le G d_i .           \tag{3}
$$
Use $P(v)\ge1$ satisfying
$$
                  P(v)(1-R-v-P(v)a/2)\ge1.
$$
By taking the first possible mass above $P(v)d_i$ in (3), we see the total is at most $P(v)d_i$. Put $P=P(V)$.

Suppose an extra move occurs, and consider a violating subset just before the last move, with union mass $l>V$. Then $l<w/\beta$. Its triggers and all previously assigned points have misses at most $l$, including because the extra moves choose the smallest remaining list. By applying (3) to a subset of mass in $(\beta l,\beta l+\rho]$,
$$
                  \beta l(1-R-(1+\beta/2)l)<a .
$$
The left side is concave. It is at least $a$ at $L$ and at $w/\beta$, for $L$ used by the certificate. Hence $l<L$. Put $P_2=P(L)$. The union of the previously assigned points and the violating subset has mass $x_i-\rho+t$. It follows that
$$
                     x_i\le P_2d_i-\beta l+\rho .            \tag{4}
$$
The check $(P_2-P)a\le\beta V-R$ gives $x_i\le P d_i$. Without extra moves this already follows from (3).

The nonnegative bound in (2) is (3) for the assigned points. To check the other bound it suffices to have $x_i(l_i+x_i/2+\rho/2)\le\eta d_i$. For $l_i=V$ use $\eta\ge P-1$ and the defining inequality for $P$. Otherwise, (4) implies $P_2 d_i+\rho\ge\beta V$, so $P_2 d_i+\rho\le Fd_i$ with $F=P_2/(1-R/(\beta V))$. Also $l_i\le l\le(Fd_i-x_i)/\beta$. Maximizing the resulting quadratic gives the sufficient condition
$$
                 \eta\ge \frac{a F^2}{2\beta(2-\beta)}+\frac{RP}2 .
$$
This is used only if $L>V$.

## 3. Loads and the order left over

Let $Y$ be the remainder after removing $C_i\cup X_i$ for all light $i$. Every point in $Y$ meets at most one light pivot, and the points that meet one are precisely the remaining triggers. Write
$$
         \mu(Y)=h+z,\qquad z=\rho+D_L-\sum_i x_i,\qquad
         -(P-1)A\le z\le\min(1,A+R).
$$
All sums in this section use light indices. Counting doubles and then applying (2) gives
$$
 \sum_i m_i\le 1-p_0+z-D_L,\qquad
 \sum_i H_i\le\eta D_L+z.                                   \tag{5}
$$
For any subset of the remaining triggers of mass $t$ and union list mass $l$, (3) with the assigned points counted separately gives, as in [the fractional assignment argument](completion.md),
$$
 t(J_0-l)\le H_i,\qquad J_0=1-x-w/2-R/2 .
$$
The union has $l\ge V$ when nonempty. Put $C=1/(J_0-V)$. If $V\le l\le J_0-V$, then $l(J_0-l)\ge V(J_0-V)$, so $t/l\le C H_i/V$. For $l\ge J_0-V$ use $t/l\le C m_i$. Let $p_i$ be the maximum $t/l$ over nonempty subsets of remaining triggers at $i$, zero if there are none. This is the least load cap per member by max-flow. Together with Section 2 and $l\ge V$ this gives
$$
             p_i\le\min\{\beta,\ m_i/V,\ C\max(H_i/V,m_i)\}.
$$

Throughout the rest of the proof use one interval $u\le z\le v$ of the certificate. Define
$$
 A_-=\max(0,u-R,-v/(P-1)),\qquad
 A_+=\min(A,1-p_0+v),\qquad
 W_0=1-p_0+v-A_-,\qquad H_0=\eta A_++v .
$$
Thus $A_-\le D_L\le A_+$, and $W_0,H_0$ bound the two sums in (5) respectively. Empty cases may be discarded. Since $\eta\ge V$, (5) gives
$$
 \sum_i p_i\le p=\min\left\{\frac{W_0}V,\,
 C\left(1-p_0+v+\frac{(\eta-V)A_++v}{V}\right)\right\},\qquad
 \sum_i d_i p_i\le q=\min(ap,\beta A_+).                    \tag{6}
$$

## 4. Controlling the partition cost

Write
$$
 D=\frac{e(Y)}{r^2}-\frac{G}{2}h-(1-\rho/2)z,\qquad
 \mathcal R(b)=\sum_i b_i\frac{e(C_i,Y)}{r^2}
               +\sum_{i<j} b_i b_j\frac{e(C_i,C_j)}{r^2}
$$
for a nonnegative load vector $b$. Use [the random completion and energy estimates](completion.md). They give a graph $J$ on $Y$ with independence number at most $h$ by adding edges of total mass $E\le\mathcal R((p_i))$. For any $0\le b_i\le1$, $\sum b_i\le p'$, $\sum d_i b_i\le q'$, and $R(h+p')\le1/2$, we have
$$
 D+\mathcal R(b)\le K(p',q')=\frac R2(h+p')^2+\frac12\max(0,q'-u)^2 .
$$
Indeed in (2) there the terms involving $s=z-\sum d_i b_i$ have nonpositive sum for $s\ge0$, since $s\le1$ and $\rho(h+\sum b_i)\le1/2$. For $s<0$ use $s^2\le\max(0,q'-u)^2$ and omit the nonpositive linear term. The variance contribution in the bracket is at most $\sum b_i/2$. At zero load use the sharper
$$
 D\le K_0= R\binom h2-(1-hR)\max(0,u)+\max(u^2,v^2)/2.
$$

### Saving on the auxiliary graph

Use $s_+=\max(s,0)$ for a positive part. We claim the addition cost can be chosen to satisfy
$$
 E\le\mathcal R((p_i))-V\sum_i p_i\big(p_i(1-d_i)-m_i\big).
$$
Every summand being subtracted is nonnegative, by using the entire trigger set to bound $p_i$ from below. For $p_i>0$ take a subset attaining the maximum ratio, of mass $y=p_i l$ and list union $U_i$ of mass $l\ge V$. All edges from this subset to $C_i\setminus U_i$ are present. Their contribution to $p_i e(C_i,Y)/r^2$ is $p_i y(1-d_i-l)$. But in the directed count of possible new edges, a representative in $C_i\setminus U_i$ is possible only from the other triggers at $i$. Hence the expected cost from these edges is at most $y(m_i-y)$. This saves $y(p_i(1-d_i)-m_i)$. The savings are simultaneous since the terms being bounded are indexed by the private clique of the replacement. Use the usual load bounds on all other edges.

Put $q'=\sum_i d_i p_i$. Multiply each saving by $d_i/a\le1$ and use Cauchy–Schwarz, in the form $\sum_i d_i p_i^2\ge(q')^2/A_+$. Since $\sum d_i p_i m_i\le\beta\min(aW_0,w A_+)$, the saving is at least $C_*((q')^2-q_0^2)_+$, where
$$
 C_*=\frac{V(1-a)}{a A_+},\qquad
 q_0=\min\left(q,\sqrt{\frac{\beta A_+\min(aW_0,w A_+)}{1-a}}\right).
$$
If $A_+=0$, take $C_*=q_0=0$.

For $1\le t\le1/\beta$, the load vector $(tp_i)$ is admissible in the energy estimate and $\mathcal R((tp_i))\ge t\mathcal R((p_i))$. Hence $D+tE\le K_t$ for
$$
 K_t=\tfrac R2(h+tp)^2+\tfrac12(tq_0-u)_+^2
       +t(-u)_+(q-q_0)+t(t/2-C_*)_+(q^2-q_0^2).
$$
Indeed if $q'>q_0$, integrate the derivative bound $t^2s+t(-u)_+$ for $(ts-u)_+^2/2$ from $q_0$ to $q'$, then subtract $tC_*((q')^2-q_0^2)$. This works also with $q_0$ rounded upward and capped by $q$, and $C_*$ rounded downward. For $q'\le q_0$ simply omit the saving.

By quadratic Turán on $J$, $D+E\ge0$. Interpolating with the zero-load bound gives
$$
 0\le D+E\le U:=\min(K_1,(1-\beta)K_0+\beta K_{1/\beta}),
 \qquad E\le\frac{\beta K_{1/\beta}}{1-\beta}.                \tag{7}
$$
If $U<0$ this interval is impossible.

### Partitioning the auxiliary graph

Partition $J$ into $h$ parts minimizing its internal missing-pair mass $M'$, allowing empty parts. By [the deletion lemma](deletion.md), $M'\le D+E$. In **any** partition with auxiliary cost at most $D+E$, the original cost is at most $D+2E\le K_2$ since $\beta\le1/2$. By (1) the sum of positive deviations of part masses from one is then at most $K_2/G$, and their signed sum is $z$. Consequently each mass is at least $q_{\min}=1+u-K_2/(1-R)$.

When $q_{\min}>0$, use any certified entry $(U_*,\theta)$ of [deletion.py](deletion.py) for which $U\le U_*q_{\min}^2$. The deletion lemma gives $M'\le\theta(D+E)$. We may always take $\theta=1$ without a table entry. After removing the added edges the original cost of this partition is bounded by
$$
             M=\min\left(K_2,\theta U+\frac{\beta K_{1/\beta}}{1-\beta}\right).
$$
In particular $M\ge Gz$ by (1), so if $B=M-\min((1-R)u,u)<0$ the interval is impossible.

## 5. Moving a nearly complete trigger

Keep the light assignments for now. Partition $Y$ into $h$ heavy rows minimizing internal missing pairs in the original graph. By Section 4 their total cost is at most $M$. The term heavy row will refer to these partition classes, which need not contain the original heavy cliques.

For a vertex $y$ in any row write $A_y$ for the mass of its nonneighbors there, excluding itself. Set
$$
 \xi=R+a(1/(2\sigma)-1),\quad \lambda=\xi+\sigma,\quad
 U_0=1-a-\xi,\quad c=U_0-\tau .
$$
While a remaining trigger $y$ at $i$ misses less than mass $\tau$ in $C_i$ and has $A_y>c$, move it to $X_i$. After each such move, minimize the heavy cost again on the remaining vertices. Each move reduces this cost by at least $\rho c$ even before minimization, so the total mass $t$ moved is at most $M/c$. Denote the final subset of $Y$ by $Y'$. Use
$$
         J_*=(1-c)M/c,\qquad B_*=B+J_*.
$$
The final heavy cost $M_h$ is at most $M-ct$. For a heavy row of mass $1+\delta$ the quantity $W(\text{row})-G\delta$ is nonnegative. Its sum over heavy rows is
$$
 M_h-G(z-t)\le M-Gz+(1-c)t\le B_* .
$$
Notice that all the estimates on the loads for ordinary replacements can still use the **initial** $Y,X_i$, since the remaining triggers are a subset of the original triggers.

For a light row put $V_3=\max(V,L,\tau)$, $P_3=P(V_3)$, $x_3=P_3a$. Its final assigned mass is at most $P_3d_i$ by (3). For any point in any light row we have
$$
  A_y\le b_{\max}=\max\big(x_3+\max(V,\tau),P_2a+(1-\beta)L+R\big).
$$
Indeed the first expression works if all assigned points miss at most $\max(V,\tau)$ in $C_i$. Otherwise the last extra move of Section 2 at this row had list mass above $\tau$. Every trigger left there had at least that many options, so no move in Section 5 used this row. Now apply (4) with the union mass $l\le L$, adding the maximum miss mass at most $l$. Moreover $x_3+V\le\sigma$, so if $A_y>\sigma$ the point must have been assigned from a double with a heavy partner. Its only light pivot neighbor is its own.

## 6. Credits and the final accounting

For a vertex outside a light row, give credit $n-\xi$ whenever the mass $n$ of its neighbors in $C_i$ is at least $\lambda$. For a vertex outside a heavy row $B_i$ of mass $1+\delta_i$, give credit $n-\delta_i-\gamma_i$ when this is at least $\sigma$, where $n$ counts contacts into the whole row and
$$
                         \gamma_i=R+\frac{W(B_i)-G\delta_i}{2\sigma}\le\gamma=R+B_* /(2\sigma).
$$
All other credits are zero. By the row inequality (2) of [pair.md](pair.md), each final row has missing-pair mass at least $G$ times its deviation plus $\rho$ times all credits from it. For a heavy row the definition of $\gamma_i$ gives the hypothesis directly. For a light row with final assigned mass $x'$, the discount minus deviation is $\xi+d_i-x'\ge R$ since $x'\le P_3d_i$ and $P_3\le1/(2\sigma)$. The required estimate follows from
$$
 Gd_i-x'(1-V_3-x'/2-\rho/2)
               \le 2\sigma(\xi+d_i-x'-\rho).
$$
Indeed $1-V_3-x_3/2-R/2\ge 2\sigma$, and $d_i\le a$.

Let $C(y)$ denote the total credit received by a vertex. We prove two statements in Section 7.

1. If $C(y)<A_y$, then $A_y\le\sigma$.
2. Every missing pair within one row has an endpoint of positive credit.

Together these suffice. Every positive credit is at least $\sigma$, so a vertex with any credit can pay for all of its own internal missing pairs. The total internal missing-pair mass is therefore at most $\rho\sum_y C(y)$. Summing the row inequalities gives at least $G\rho$ more, since the rows partition mass $k+\rho$. This is impossible.

## 7. Extending a prescribed set

To prove the two statements, prescribe either one vertex or an internal missing pair, a set of size $j=1,2$. In the single case ask for one representative avoiding the prescribed vertex from each heavy row, including its own if heavy. In the pair case omit the row of the pair, whether heavy or light. Complete all required light pivots. In either case the prescribed set and these choices, if independent together, would have size $k+1$.

A required light pivot adjacent to some prescribed point is called affected. There are at most $j$ such pivots. For heavy-row points this follows from the trigger rule. For a pair in a light row, their supports contain its exempt pivot and at most one more pivot each. In the single light case the only possible violation has its own light pivot as its only light neighbor, by Section 5.

Use the extension argument of [completion.md](completion.md), with the fractional loss variant. We spell out the numerical estimates. A required heavy list is the set of its row's vertices avoiding the prescribed points, excluding those points themselves. For an affected light pivot use the list in its private clique avoiding the prescribed set. For an ordinary required light pivot $i$, the original pivot can be kept unless a chosen heavy representative is a trigger at $i$. The options in that case must avoid the prescribed set as well as that trigger.

### Ordinary loads

Use
$$
 J_j=1-x-w/2-R/2-j\lambda,\qquad J_j\ge w>0 .
$$
Write $J=J_j$ locally. Take $D_*=J$ or any $D_*\ge J$ satisfying
$$
 D_*(1-w)\le J,\qquad D_*+a(1/(2D_*)-1)_+\le J+w/2 .
$$
All choices are made by [uniform.py](uniform.py). Set $L_j=\min(W_0,H_0/D_*)$.

Suppose the prescribed points block at most $j\lambda+\Delta_i$ of $C_i$, with $\Delta_i\ge0$. In the pair case the violation we are testing has both credits zero, so $\Delta_i=0$. In the single case write $A_y=b>\sigma$ and $C(y)<b$. On the ordinary rows take $\Delta_i=(n_i(y)-\lambda)_+$, where $n_i(y)$ counts contacts into $C_i$. If any of these numbers is positive then at least one credit of size $\sigma$ occurs in addition to their sum, so $\sum_i\Delta_i\le b-\sigma$.

We claim that on each ordinary row a load of $m_i/J$ suffices after losing at most $H_i/D_*+m_i\Delta_i/J$ of trigger mass. Fix this $i$, write $m=m_i,H=H_i$, and consider a subset of the current triggers of mass $s>0$ with union of **remaining** options of mass $\ell$. The original union mass is at most $\ell+j\lambda+\Delta_i$. By (5) of [completion.md](completion.md) we have
$$
 \ell+\Delta_i\ge J+w/2+x-x_i-s/2-H/s .
$$
We need $s\le H/D_*+m(\ell+\Delta_i)/J$ by max-flow. For $D_*=J$ use $s\le m\le w$ directly. Otherwise it suffices to work on $H/D_*\le s\le m$. Subtract $J(s-H/D_*)/m$ from the displayed right side. The result is concave, so test only the endpoints, using the right limit at zero if $H=0$.

* At $H/D_*$, use $x-x_i\ge H$ and $H\le a$, followed by the second bound on $D_*$.
* At $m$ the difference is at least $H+(w-m)/2-(H/m)(1-J/D_*)$. This is nonnegative, using $H/m\le D_*$ and $(1-m)D_*-J\le(w-m)/2$. The last inequality holds at $m=0,w$, hence throughout the interval.

This proves the claim. Loss on a row is also at most $m_i$. On all heavy lists together the total loss is therefore at most $L_2$ for a pair and $L_1+w(b-\sigma)/J_1$ for a single point.

### Weighting the extension test

Let $f_i=m_i/J_j$ on ordinary light indices, $f_i=0$ on other light indices. Then
$$
  \sum f_i\le P_j=W_0/J_j,\qquad
  \sum d_i f_i\le Q_j=\min(aW_0,w A_+)/J_j.
$$
Take $0<\alpha\le1$ with $\alpha h\ge1$. For an energy estimate include each final heavy row independently with probability $\alpha$, each ordinary private clique independently with probability $\alpha f_i$, and every affected private clique with probability one. The probabilities on any exempt light indices are zero. Denote the expected crossing edge mass between included groups by $Z_\alpha$. We have
$$
 Z_\alpha/\alpha\le T_j(\alpha):=M+
 \frac{R[\alpha(h+P_j)+j]^2+[\alpha(Q_j-u)+ja]_+^2}{2\alpha}+R v_+ . \tag{8}
$$
Indeed if the rows and private cliques have respective deviations $\delta_i$, missing masses $M_i$ and inclusion probabilities $\pi_i$, put $L'=\sum\pi_i$ and $s=\sum\pi_i\delta_i$. Applying the same two complementary Turán bounds as in (2) of [completion.md](completion.md), then subtracting expected internal edges, gives
$$
 \begin{aligned}
 Z_\alpha\le{}&\sum_i\pi_i M_i+
 \rho\left[\binom{L'}2+(L'-1)s+
                  \sum_i\pi_i(1-\pi_i)(1/2+\delta_i)\right]\\
 &+\tfrac12(s^2-\sum_i(\pi_i\delta_i)^2)-G s_+ .
 \end{aligned}
$$
Here the missing mass term is $\alpha M_h$, and the last sum inside the bracket is at most $L'/2+\alpha(1-\alpha)(z-t)_+$. We have $1\le L'\le\alpha(h+P_j)+j$, $\rho L'\le1/2$, and $s\le1$. As in Section 4, for $s\ge0$ the remaining $s$ terms have nonpositive sum. For $s<0$ use $-s\le\alpha(Q_j-u+t)+ja$. After division by $\alpha$, apply $M_h\le M-ct$. On $0\le t\le M/c$ the derivative of the positive-part square term after division is at most $(Q_j-u+M/c)_++ja\le c$, as checked. Thus using $t=0$ as an upper bound proves (8).

Suppose, after all weight losses, every required heavy list has mass at least $D_0>0$, every two such lists have product of masses at least $D_0D_1$, and every affected light list has mass at least $l>0$. It suffices to check
$$
      D_0\min(\alpha D_1,l)>T_j(\alpha),
      \qquad l^2/\alpha>T_j(\alpha)\ \text{if two light indices are affected}. \tag{9}
$$
In fact, choose independently from the heavy lists with probabilities proportional to retained weights. Choose uniformly from each affected light list and make ordinary replacements according to the fractional assignments conditional on the triggering choices. In the conflict count a pair involving two heavy choices, including any replacements thereby triggered, costs at most the corresponding normalized edge contribution divided by $D_0D_1$, with a factor $f_i$ for each ordinary replacement. For an affected choice paired with a heavy choice or its replacement use $D_0l$ in the denominator. For two affected choices use $l^2$. The factors $f_i$ follow by summing the replacement probabilities over triggers. A replacement cannot conflict with its own triggering point. When several choices trigger the same pivot the options for just one of them are needed, as in [completion.md](completion.md). The crossing terms in $Z_\alpha/\alpha$ carry precisely the factors $\alpha,1,1/\alpha$ respectively in addition to those loads. By (8) and (9) the expected number of conflicts is below one. This gives the forbidden independent set.

### Two prescribed points

Suppose both endpoints have zero credit. In each required heavy row $B_i$ they each have fewer than $\delta_i+\gamma_i+\sigma$ contacts by mass. The available list has mass at least $F_*-\epsilon_i$, where
$$
 \begin{aligned}
 F_*&=1-2R-2\sigma,\\
 \epsilon_i&=\delta_i+\frac{W(B_i)-G\delta_i}{\sigma}
       =\frac{W(B_i)}{G}+(1/\sigma-1/G)(W(B_i)-G\delta_i)\ge0 .
 \end{aligned}
$$
These reductions sum to at most $M/(1-R)+(1/\sigma-1)B_*$. In a product of two lists one may put the entire total reduction, including weight losses, on one list. Thus use
$$
 D_1=F_*,\quad D_0=F_*-M/(1-R)-(1/\sigma-1)B_*-L_2,
           \qquad l=1-a-2\lambda .
$$
Here $l$ follows from zero credit at affected light cliques. Round $\alpha=l/F_*$ downward. Then $\alpha D_1\le l$ and $l^2/\alpha\ge\alpha D_0D_1$. The program checks positivity and (9).

### One prescribed heavy point

Assume $b=A_y>\sigma$ and $C(y)<b$ for a point in a heavy row. Its own list has mass $b$. In any other heavy row the mass is at least $b$, since moving the point there cannot improve the final partition. Also it is at least $1-\gamma-b$, by the credit rule. An affected light list has mass at least $U_0-b$. If $b>c$ it must have mass at least $\tau$ as well, since Section 5 stopped. For $b\le c$ the former bound already gives $\tau$.

Use
$$
 D_0=b-L_1-w(b-\sigma)/J_1,\qquad
 D_1=\max(b,1-\gamma-b),\quad l=\max(\tau,U_0-b).
$$
For a product of two heavy lists one may put the entire loss on the initially shorter one. The program checks positivity and (9) on $[\sigma,0.32]$, $[0.32,0.55]$ and $[0.55,c]$, using $\alpha=1,0.65,0.35$ respectively. The first factor is nondecreasing. For the product with $\alpha D_1$ the function is concave up to $(1-\gamma)/2$ and nondecreasing afterwards. For the product with $l$ this holds with switching point $c$. Hence we check the endpoints and the first switching point, which lies in the middle interval. The test at $c$ with $\alpha=0.35$ suffices for all $b>c$.

### One prescribed light point

In this case Section 5 gives $\sigma<b\le b_{\max}$, and the only affected light clique is the point's own private clique. At most $x_3$ of its internal nonneighbors are outside that clique. Every heavy list has initial mass at least $1-\gamma-b$ by the credit rule. Thus use
$$
 D_1=1-\gamma-b,\quad D_0=D_1-L_1-w(b-\sigma)/J_1,\quad l=b-x_3.
$$
Check positivity and (9) at the two endpoints, with $\alpha=0.45$. The product with $l$ is concave and the other product is nonincreasing as long as both factors are positive. This finishes the extension tests, hence the contradiction of Section 6.

## 8. Arithmetic

Run the following commands with Python 3 in this directory.

```text
python -B contacts.py
python -B deletion.py
python -B uniform.py
```

Only the standard library is used. The last script reads the table of the second one, so the separate run of the latter is needed to verify the constants. In [uniform.py](uniform.py) the scale is $S=600{,}000{,}000{,}000$, and each nine-digit block in the third column specifies $(\sigma,\beta,\tau)$ in thousandths for one value of $g$, starting at zero. Quadratic roots used in Section 2 serve to propose parameters that are then tested by the defining inequalities. The denominator $D_*$ is checked directly, with fallback $J$. Upper estimates round up and lower estimates round down. The bound $K_t$ is nondecreasing in $t$, so rounding $1/\beta$ upward in its evaluation is valid. In the switching-point test for a heavy point, round the argument and the value of $D_1$ down and use an upper bound on the argument for the decreasing term in $l$.

The intervals for $z$ have length at most $1/2000$, including both endpoints. They do not discretize $z$. The certificate checks 97 cases, 59,644 intervals, and reaches both types of extension test in 10,353 intervals. The least final product margin in those tests exceeds $0.00196$. These are checks of the numerical inequalities. The graph arguments need independent review.

