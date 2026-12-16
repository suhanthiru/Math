# A proposed uniform bound for Erdős 617

**Research draft, 15 December 2026.** The following argument aims to prove the conjecture for every integer $r\ge6{,}000$. The proofs below and in the linked local notes require independent review. The two arithmetic certificates here can be run with a standard Python interpreter. They check finite inequalities, leaving the graph-theoretic implications to the reader.

The starting point is the line and pivot method of [Larmer](https://github.com/jacklarmer/erdos-617/blob/main/eight.md). We use the row credits, fractional matching, growth of an exceptional set, and evaluations at different scales developed in the series of cutoff proofs summarized in [Sneiderman's argument for 9,825](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff-9825/Argument.md). The changes here include moving small-list triggers until a fractional assignment is possible, constructing an ordinary auxiliary graph, bounding its minimum partition cost by a product argument, and moving certain vertices a second time after finding the partition. No external large-order assertion is used as a black box.

## 1. Setup

Suppose there is a coloring of $K_{r^2+1}$ in $r$ colors for which the graph of each color has independence number at most $r$. Write $\rho=1/r$, $R=1/6000$, and $G=1-\rho$. All vertex masses are divided by $r$, all edge masses by $r^2$. Let $W(B)$ denote the mass of unordered pairs inside $B$ absent from a selected color. For any $B$ we have
$$
                    W(B)\ge G(\mu(B)-1),                 \tag{1}
$$
where $\mu$ is vertex mass. The ordinary complementary Turán bound in each of the other colors gives this and the stronger edge bound used in Section 4.

Apply [the reduction removing full cliques](peeling.md), including [its packing lemma](full-lines.md). It allows removing edges without giving any color a larger independence number than $r$. We obtain an induced graph in a selected color on $kr+1$ vertices, with independence number $k$, no clique of size $r$, and $k$ independent pivots. The support of a point is the set of pivots in its closed neighborhood. The points of support just $i$ form a private clique $C_i$, including pivot $i$. All other points, called doubles, have support size two. There are at most $r$ doubles. Write $d_i=1-\mu(C_i)$, so $d_i\ge\rho$ and $\sum_i d_i<1$. In decreasing order, [the two-largest-deficits argument](pair.md) gives $d_1+d_2>0.235$.

We may assume $k>20$ by [the local theorem](local.md), since $6\cdot20^2<6000$ and the local argument uses only the edge bounds and disjointness of the colors. Equivalently use [the weighted partition criterion](arrival.md). Initially take the largest 14 deficits as heavy indices. Let $a_0\le d_{15}\le a$ be the corresponding interval in [cutoff.py](cutoff.py), with endpoints given in thousandths. The intervals cover all possibilities, since $13d_{15}<0.765$. On the remaining light indices,
$$
            d_i\le a,\qquad D_L=\sum_{\rm light} d_i\le A=0.765-12a_0 .
$$
While a light pivot is on more than mass $w=0.167$ of doubles with a heavy partner, make it heavy. Each move makes more than $w$ mass of previously noninternal doubles internal to the heavy indices. Hence the number $g$ of moves is at most five. Now there are $h=14+g$ heavy indices. Put $p_0=gw$, a lower bound on the mass of internal doubles. The light deficit estimates persist.

Fix the parameters $(\sigma,\beta,\tau)$ from the arithmetic certificate, indexed by the original deficit interval and $g$. In what follows, all numerical inequalities about parameters are required for the corresponding case only. Section 8 explains the check.

## 2. Enlarging the light cliques

Set $V=\max(0.04,a+R)$. Assign each light–light double to a light support where it misses mass at most $V$ of the private clique. Indeed if the two misses are $p,q$, then $(p-\rho)(q-\rho)\le d_i d_j$ by the calculation in [pair.md](pair.md). Also assign each heavy–light double to its light support if its miss mass there is at most $V$. Use $X_i$ for all points assigned to $i$. The still unassigned heavy–light doubles at $i$ form its trigger set.

We next control how often a member of $C_i$ might be needed as a replacement. Each trigger has a list of nonneighbors in $C_i$. As long as some subset of triggers of mass $t$ has union of lists of mass $l$ with $t>\beta l$, move a trigger with **smallest** list among all current triggers to $X_i$. The process is finite. At termination the max-flow argument of [completion.md](completion.md) gives a probability distribution on the list of each remaining trigger, with total load at any member at most $\beta$.

Write $x_i=\mu(X_i)$ at this termination, $m_i\le w$ for the remaining trigger mass, and $l_i$ for the maximum of $V$ and all misses of points in $X_i$. We record the bounds
$$
 x_i\le P d_i\le x=Pa,\quad
 H_i:=G d_i-x_i(1-l_i-x_i/2-\rho/2)\ge0,\qquad
 H_i\le d_i-x_i+\eta d_i.                                  \tag{2}
$$
Upper bounds such as $x$ can always be rounded up. The constants are given below.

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
The union has $l\ge V$ when nonempty. Put $C=1/(J_0-V)$. If $V\le l\le J_0-V$, then $l(J_0-l)\ge V(J_0-V)$, so $t/l\le C H_i/V$. For $l\ge J_0-V$ use $t/l\le C m_i$. Together with the choice rule in Section 2 and $l\ge V$, the load needed per member of $C_i$ can be taken to be
$$
             p_i=\min\{\beta,\ m_i/V,\ C\max(H_i/V,m_i)\}.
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

Write $K_t=K(tp,tq)$ for $1\le t\le1/\beta$. Since scaling the loads by $t$ increases $\mathcal R$ at least $t$-fold, $D+tE\le K_t$. By quadratic Turán on $J$, $D+E\ge0$. Interpolating with the zero-load bound gives
$$
 0\le D+E\le U:=\min(K_1,(1-\beta)K_0+\beta K_{1/\beta}),
 \qquad E\le\frac{\beta K_{1/\beta}}{1-\beta}.                \tag{7}
$$
If $U<0$ this interval is impossible.

Partition $J$ into $h$ parts minimizing the internal missing-pair mass $M'$, allowing empty parts. Initially $M'\le D+E$, by the minimum-degree proof in [completion.md](completion.md). Suppose $M'\le\theta(D+E)$, starting at $\theta=1$. Put $t=\max(\theta,\beta/(1-\beta))$. Then
$$
 M'+E \le M:=\min\left(K_2,\ t K_{1+1/t},\
                     \theta U+\frac{\beta K_{1/\beta}}{1-\beta}\right).
$$
Here $\beta\le1/2$. The middle estimate is $M'+E\le t(D+E)+E$. Thus the same partition in the original graph has missing-pair mass at most $M$.

In that partition (1) bounds the sum of positive deviations of the part masses from one by $M/G$. The sum of signed deviations is $z$, so the minimum mass is at least $q_0=1+u-M/(1-R)$. The crossing edge mass $Z$ in $J$ is at most $D+E+M'\le (1+\theta)U$. If $s=\sqrt{(1+\theta)U}<q_0/2$, the [partition lemma](partition.md) gives
$$
       M'\le\frac{s}{q_0-s} Z
         \le\frac{s}{q_0-s}(D+E+M'),
 \qquad M'\le\frac{s}{q_0-2s}(D+E).
$$
We can reduce $\theta$ accordingly. The program calculates $M$ up to six times, stopping early if this test is unavailable. The last value remains an upper bound. In particular $M\ge Gz$ by (1), so if $B=M-\min((1-R)u,u)<0$ the interval is impossible.

## 5. Moving a nearly complete trigger

Keep the light assignments for now. Partition $Y$ into $h$ heavy rows minimizing internal missing pairs in the original graph. By Section 4 their total cost is at most $M$. The term heavy row will refer to these partition classes, which need not contain the original heavy cliques.

For a vertex $y$ in any row write $A_y$ for the mass of its nonneighbors there, excluding itself. Set
$$
 \xi=R+a(1/(2\sigma)-1),\quad \lambda=\xi+\sigma,\quad
 U_0=1-a-\xi,\quad c=U_0-\tau .
$$
While a remaining trigger $y$ at $i$ misses less than mass $\tau$ in $C_i$ and has $A_y>c$, move it to $X_i$. After each such move, minimize the heavy cost again on the remaining vertices. Each move reduces this cost by at least $\rho c$ even before minimization, so the total mass $t$ moved is at most $M/c$. Denote the final subset of $Y$ by $Y'$. Use
$$
         J_*=(1-c)M/c,\qquad B_*=B+J_*,\qquad d=M/(1-R).
$$
The final heavy cost $M_h$ is at most $M-ct$. For a heavy row of mass $1+\delta$ the quantity $W(\text{row})-G\delta$ is nonnegative. Its sum over heavy rows is
$$
 M_h-G(z-t)\le M-Gz+(1-c)t\le B_* .
$$
Every positive heavy deviation is at most $d$. The crossing edges of the original graph on $Y'$ have mass
$$
       F\le D+(1-\rho/2)t+M_h\le D+M+J_* .                  \tag{8}
$$
This follows by subtracting the counts within the heavy rows from $e(Y')\le e(Y)$ and discarding half the sum of squared deviations. Notice that the energy bound and load estimates still use the **initial** $Y,X_i$.

For a light row put $V_3=\max(V,L,\tau)$, $P_3=P(V_3)$, $x_3=P_3a$. Its final assigned mass is at most $P_3d_i$ by (3). Each point of a final light row has $A_y\le\sigma$, as follows.

* If all its assigned points miss at most $\max(V,\tau)$ in $C_i$, use $x_3+\max(V,\tau)\le\sigma$.
* Otherwise the last extra move of Section 2 at this row had list mass above $\tau$. Every trigger left there had at least that many options, so **no move in Section 5** used the row. By (4) the sum of assigned mass and maximum miss mass is at most $P_2a+(1-\beta)L+R\le\sigma$.

## 6. Credits and the final accounting

For a vertex outside a light row, give credit $n-\xi$ whenever the mass $n$ of its neighbors in $C_i$ is at least $\lambda$. For a vertex outside a heavy row of mass $1+\delta$, give credit $n-\delta-\gamma$ when this is at least $\sigma$, where $n$ counts contacts into the whole row and
$$
                         \gamma=R+B_* /(2\sigma).
$$
All other credits are zero. By the row inequality (2) of [pair.md](pair.md), each final row has missing-pair mass at least $G$ times its deviation plus $\rho$ times all credits from it. For a heavy row the preceding bound $B_*$ proves the hypothesis. For a light row with final assigned mass $x'$, the discount minus deviation is $\xi+d_i-x'\ge R$ since $x'\le P_3d_i$ and $P_3\le1/(2\sigma)$. The required estimate follows from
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

To prove the two statements, prescribe either one vertex or an internal missing pair, a set of size $j=1,2$. In the single case an alleged violation must be in a heavy row. Ask for one representative avoiding the prescribed vertex from each heavy row, including its own. In the pair case omit the row of the pair, whether heavy or light. Complete all required light pivots. In either case the prescribed set and these choices, if independent together, would have size $k+1$.

A required light pivot adjacent to some prescribed point is called affected. There are at most $j$ such pivots. For heavy-row points this follows from the trigger rule. For points of a light row, their supports contain its own exempt pivot and at most one more pivot.

Use the extension argument of [completion.md](completion.md), with the fractional loss variant. We spell out the numerical estimates. A required heavy list is the set of its row's vertices avoiding the prescribed points, excluding those points themselves. For an affected light pivot use the list in its private clique avoiding the prescribed set. For an ordinary required light pivot $i$, the original pivot can be kept unless a chosen heavy representative is a trigger at $i$. The options in that case must avoid the prescribed set as well as that trigger.

### Ordinary loads

Use
$$
 J_j=1-x-w/2-R/2-j\lambda,\qquad
 L_j=\min(W_0,H_0/J_j).
$$
The certificate requires $J_j\ge w>0$. Suppose the prescribed points block at most $j\lambda+\Delta_i$ of $C_i$, with $\Delta_i\ge0$. In the pair case the violation we are testing has both credits zero, so $\Delta_i=0$. In the single case write $A_y=b>\sigma$ and $C(y)<b$. Take $\Delta_i=(n_i(y)-\lambda)_+$, where $n_i(y)$ counts contacts into $C_i$. If any of these numbers is positive then at least one credit of size $\sigma$ occurs in addition to their sum, so $\sum_i\Delta_i\le b-\sigma$.

On each ordinary row we can use load $m_i/J_j$ after losing at most $(H_i+m_i\Delta_i)/J_j$ of trigger mass. In fact, for any subset of its triggers of mass $t'$ and union of **remaining** options of mass $l'$, the original union mass is at most $l'+j\lambda+\Delta_i$. The estimate of Section 3 gives
$$
             t' J_j\le H_i+t'(l'+\Delta_i)
                      \le H_i+m_i(l'+\Delta_i).
$$
Apply the max-flow argument. Loss on a row is also at most $m_i$. Thus on all heavy lists together the total loss is at most $L_2$ for a pair, or $L_1+w(b-\sigma)/J_1$ for a single point. Original $X_i,m_i$ suffice because any subset of the triggers in $Y'$ was also a subset at the end of Section 2.

Allow load at most one on each affected row. Then upper bounds for the total load and its deficit-weighted sum are
$$
              P_j=W_0/J_j+j,\qquad
              Q_j=\min(aW_0,w A_+)/J_j+ja.
$$
Write
$$
                         T_j=M+J_*+K(P_j,Q_j).
$$
If each required heavy list after the losses has mass at least $D_0>0$, and every two such lists have product at least $D_0 D_1$, and each affected light list has mass at least $D_1>0$, we will get a contradiction from
$$
                         D_0 D_1>T_j .                     \tag{9}
$$
For two affected light lists we require $D_1\ge D_0$. With at most one such list there is no ordering requirement.

To see this, sample independently from the heavy lists using their retained weights. Sample uniformly in each affected light list. Choose ordinary replacements using the fractional assignments for any resulting triggers. One affected list of mass $u_i$ can use load $D_1/u_i\le1$ in the conflict count. The expected number of conflicts is at most $(F+\mathcal R(\text{loads}))/(D_0 D_1)$. For conflicts involving two affected lists use $D_1^2\ge D_0D_1$, the only place this comparison is needed. The other cases follow by the one-list and two-list probabilities as in [completion.md](completion.md). This expectation is at most $T_j/(D_0D_1)$ by (8) and Section 4, using the original $Y$ for the nonnegative terms of $\mathcal R$. Thus (9) supplies the forbidden independent set.

### Two prescribed points

Suppose both have zero credit. Each required heavy row retains at least $1-d-2\gamma-2\sigma$ before losses, since each prescribed point sends fewer than $\delta+\gamma+\sigma$ contacts to it. Each affected light list has mass at least $1-a-2\lambda$. Set
$$
        D_1=\min(1-d-2\gamma-2\sigma,\ 1-a-2\lambda),
             \qquad D_0=D_1-L_2 .
$$
The formula for the product remains valid because the losses on two disjoint lists sum to at most $L_2$. The program checks positivity and (9). This proves the second statement.

### One prescribed point

Assume $b=A_y>\sigma$ and $C(y)<b$ for a point in a heavy row. Its own list has mass $b$. In any other heavy row the mass is at least $b$, since moving the point there cannot improve the final partition. Also it is at least $1-\gamma-b$, by the credit rule. An affected light list has mass at least $U_0-b$. If $b>c$ it must have mass at least $\tau$ as well, since Section 5 stopped. For $b\le c$ the former bound already gives $\tau$.

We can therefore use
$$
 \begin{aligned}
 D_0(b)&=b-L_1-w(b-\sigma)/J_1,\\
 D_1(b)&=\min\big(\max(b,1-\gamma-b),\,\max(\tau,U_0-b)\big).
 \end{aligned}
$$
For the product of two heavy lists one may put the entire loss on the initially shorter one. This proves the required list conditions if $D_0,D_1>0$. To check (9) for all $b\ge\sigma$, first check it at $\sigma$. The factor $D_0$ is nondecreasing. Its product with each of the two maxima in $D_1$ is concave up to the maximum's switching point and nondecreasing afterwards. Hence only two more checks are needed, the first maximum at $(1-\gamma)/2$ and the second at $c$. Both points are at least $\sigma$. This proves the first statement.

## 8. Exact checks

Use `python -B pair.py` for the two-deficit input and `python -B cutoff.py` for this proof. The arithmetic uses only the Python standard library. For the main certificate the scale is $S=600{,}000{,}000{,}000$. Numbers representing reals are stored multiplied by $S$. The entries in the table are the three two-digit numerators over 100 of $\sigma,\beta,\tau$, in that order. The values are fixed in the file.

The estimates use upward rounding for upper bounds and downward rounding for lower bounds. For instance, the smaller quadratic roots in the choice of $P(v)$ and $L$ are rounded up and tested directly in the defining inequalities. The $P(v)$ used to bound assigned mass is multiplied by the deficit upper bound with upward rounding. The values of $K$ are increasing in both arguments. In Section 4 the scaling factor $1+1/t$ is rounded up only **in the evaluation of the upper bound**. The actual factor before rounding satisfies $1+1/t\le1/\beta$. The square root in the partition test is rounded up, while $q_0$ is rounded down.

The $z$ intervals have length at most $1/2000$, including both endpoints. No discreteness of $z$ in those units is assumed. For the last single-point test at $(1-\gamma)/2$, rounding this argument down in both the increasing first factor and the switching value of the second factor gives a lower bound. The certificate runs 90 cases over 50,700 intervals, reaching both extension tests in 7,357 intervals. Every rejection before these tests is by a necessary inequality.

This concludes the proposed upper bound. No inference about the intermediate values of $r$ is made by the calculation.

