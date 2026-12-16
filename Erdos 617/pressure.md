# Bounding the demands on the light rows

**Research draft, 16 December 2026.** This supplements [the joint payments argument](joint.md). In that argument the heavy rows are made by partitioning the graph on the remaining points. Here we first bound how many missing pairs in the light rows can arise from doubles supported on two light indices. We also allow each heavy row to spend only on missing pairs from outside itself.

## 1. Parameters and notation

Assume a counterexample with $r\ge500$. Use Sections 1–3 of [joint payments](joint.md) with the following parameters.
$$
  R=1/500,\quad G_0=1-R,\quad a=0.099,\quad w=0.285,\quad
  \beta=0.334,\quad L=0.297.
$$
Recall $\rho=1/r,\ G=1-\rho$. The [ranked estimate](ranked.md) applies here. The first two deficits sum to more than $0.36$, so the final number of heavy indices is at most 11, using $10>0.64/a+1/w$. For $h=2,\ldots,11$ use respectively
$$
        V=0.101,\ 0.101,\ 0.101,\ 0.102,\ 0.115,\ 0.136,\
        0.150,\ 0.150,\ 0.139,\ 0.125 .
$$
Replace $0.280$ in (3) and the lower bound on $b_0$ by $0.300$. The estimates through (3), including $\lambda$, are checked with these replacements by `prepare` in [pressure.py](pressure.py). These estimates apply for the tested $\sigma$.

For a light row $B_i=C_i\cup X_i$, write
$$
 M_i=W(B_i),\quad\delta_i=x_i-d_i,\quad F_i=M_i-G\delta_i .
$$
In (3) retain the original upper bound on $F_i$. **Everywhere after (3) use $H_i=F_i$**. We still have $H_i\le\lambda(Pd_i-x_i)$ and $H_i\le d_i-2\sigma x_i$. These imply the same bounds on $\sum H_i$ and $\sum p_i$ as before. We improve both below.

## 2. Missing pairs supported on light indices

In each light row retain only $C_i$ and the assigned doubles with two light supports. Write $W_i^0$ for the missing mass on the retained points. Put
$$
 q'=0.319,\quad s=\sqrt{R+a^2}\ \text{rounded upwards},\quad
 \xi=(1-a-s)/2-q',\quad
 \kappa=\frac{Pa}{2q'}+\frac{a+R}{2q'+s}.
$$
We use an upper rounding for $\kappa$ as well. Then
$$
                        \sum_i W_i^0\le\kappa\sum_i F_i .          \tag{21}
$$

To prove this, target each retained missing pair at a different light row as in (5) of [the ranked estimate](ranked.md). A P pair, consisting of one private point and one assigned double, has combined contact with the target private clique at least $1-a$. A D pair, consisting of two assigned doubles, has combined contact at least $1-a-s$.

Fix a target $i$. Let $d_P(y),d_D(y)$ be the masses of pairs incident with $y$ sent to $i$ of the two kinds, measured as degrees in vertex units. For arrivals to $B_i$ use probabilities
$$
        t_y=\frac{1}{\kappa}\left(\frac{d_P(y)}{2q'+s}
                                    +\frac{d_D(y)}{2q'}\right).
$$
Each assigned double has $d_P(y)\le a+R,\ d_D(y)\le Pa$. Each private point has $d_D(y)=0,\ d_P(y)\le Pa$. Thus the probabilities are at most one. If $T$ denotes the pair mass sent here divided by $\kappa$, then
$$
            \int t_y\le T/q',\qquad
            \int t_y(n_i(y)-\xi)\ge T .
$$
Here $n_i$ counts contacts in $C_i$. The arithmetic checks include
$$
 1-L-Pa/2-R/2\ge2q',\qquad \xi\ge R+(1/(2q')-1)a.
$$
Hence $F_i\le d_i-2q'x_i$ and $\xi\ge\delta_i+\rho+F_i/(2q')$. If $T>F_i>0$, scale all probabilities by $F_i/T$. The independent arrival argument of Section 4 in [joint payments](joint.md) gives a strict contradiction. In detail, for the scaled total mass $l$ the missing mass among arrivals is at most
$$
                        l^2/2-\rho\int t_y^2/2<l^2/2,
$$
where now $t_y$ denotes the scaled probabilities. Thus $F_i>F_i+lF_i/(2q')-l^2/2\ge F_i$. This strict form also works for single credits at equality in (10) of that note. When $F_i=0$, applying the missing-pair bound to one new point gives $n_i(y)\le\delta_i+\rho\le\xi$. Thus $T\le F_i$ in all cases. Sum to obtain (21).

## 3. The contribution from heavy partners

We next show $M_i-W_i^0\le\epsilon d_i$ for each light row, with a computable $\epsilon$ depending on $h$ and a lower bound $A_0\le D_L$.

For a row with an extra move, use $M_i\le x_i(l_i+x_i/2)$ and check $c(l_++y/2)\le0.119$ in the same intervals as (3) in [joint payments](joint.md). Take $\epsilon\ge0.119$.

Otherwise put $d=d_i,\ x=x_i$ and let $y$ be the assigned mass at $i$ with heavy partners. In particular $y\le\min(x,w(1-d/a))$. Fix a heavy partner $j$ and write $u_j$ for this part of $y$. For the two private cliques write
$$
          D_j=dd_j+\rho(1-d-d_j),\qquad
          g_j=e(C_i,C_j)\le D_j .
$$
An assigned double on these two supports misses masses $p\le V$ and $q$ in the two cliques. Set $l=G-p-q$. As in (2) of [the ranked estimate](ranked.md), $l\ge0,\ pq\le g_j,\ \int l\le D_j-g_j+u_j^2/4$ over these doubles. Thus
$$
  (G_0-V)\int p\le\int p(G-p)
       \le u_j g_j+V(D_j-g_j+u_j^2/4)
       \le\max(u_j,V)D_j+Vu_j^2/4.
$$
Summing, with $b=1-A_0$, gives $\sum_jD_j/d\le b+(\rho/d)(h(1-d)-b)$ since $d\ge\rho$ and $\sum_j d_j\le b$. Write $X=x/d,\ Y=y/d$. Count also the missing pairs among assignments with at least one heavy partner. We obtain
$$
 \frac{M_i-W_i^0}{d}
 \le dY(X-Y/2)+
 \min\left\{VY,\
  \frac{\max(V,dY)[b+(\rho/d)(h(1-d)-b)]+VdY^2/4}{G_0-V}\right\}.        \tag{22}
$$

The function `pressure` maximizes an upper bound for (22) in 192 intervals $[d_-,d_+]$ covering $0<d\le a$, using $A_0$ rounded down to a multiple of $0.01$. For $x\le d$ use $X\le1$. For $x>d$ use $X\le P(d_+,V)$ and the extra restriction $\rho/d\le X-1$ since $x-d$ is a positive multiple of $\rho$. In both cases use
$$
           Y\le\min(X,w(1-d_-/a)/d_-),\qquad
           \rho/d\le\min(1,R/d_-)
$$
with the unbounded quotients omitted. Take upper bounds in all increasing factors and $d_-$ in $h(1-d)-b$, which is nonnegative. The quadratic term increases in $Y$ up to $X$.

By (21), (22) and $\sum F_i=\sum M_i+G(z-\rho)$ on the light rows, improve the bound $H$ on $\sum F_i$ by taking the smaller of the previous value and
$$
                  \frac{\epsilon D+\max(v,G_0v)}{1-\kappa}.             \tag{23}
$$
Exclude a box with $H<0$.

There is a corresponding improvement in (4) of [joint payments](joint.md). Add the following to the minimum for $p$.
$$
                         W_0/J_0+H/(VJ_0).
$$
Indeed take a trigger subset attaining $p_i=t/l$ with mass $t$ and union of lists of mass $l>V$. Adjoining it to $B_i$ adds at most $t(l+x_i)+t(t-\rho)/2$ missing mass, so
$$
       t(J_0-l)\le t(1-x_i-(t+\rho)/2-l)\le F_i .
$$
Here $x_i+t/2\le Pd_i+w(1-d_i/a)/2\le\max(Pa,w/2)$. Divide by $l$ and sum. The remainder of Section 3 in [joint payments](joint.md) is unchanged.

## 4. Reserving the cost of each row

For a heavy row let
$$
      \widehat F_i=\min(F_i,B+H+R-M_i),\qquad
      s_i=\sqrt{\widehat F_i/B}.
$$
Use zero weights if $B=0$. Indeed the total missing mass in all rows is $\sum F_i+G\rho\le B+H+R$. All internal missing pairs of row $i$ are ineligible to receive charges from row $i$. Consequently the most that can be claimed from it is $B+H+R-M_i$, provided each missing pair in the payment procedure is charged just once.

More precisely, use Section 4 of [joint payments](joint.md), with these weights on heavy rows. If $F_i=\widehat F_i$, use (10) and the accounting lemma there. If $F_i>\widehat F_i$, use the same formula for credits, with nonnegative credit $\max(0,n_i(y)-\xi_i)$ when $s_i=0$. On removal of $y$ use **only** the amount $A_y$ out of its total available credits, split among the contributing rows up to the credits offered. In the pair step assign each remaining pair to only one eligible row, if possible. At a row with $F_i>\widehat F_i$, the charge received is at most the mass of all missing pairs outside it and hence strictly less than $F_i$. This proves the same contradiction if all pairs can be paid. Thus the prescription procedure continues to work. We still have $\sum s_i^2\le1$ and $F_i\ge B s_i^2$ on heavy rows, which suffice for the aggregate bounds.

For a light target take
$$
 \chi_0\ge 1/(2\sigma)-1,\qquad
 \chi\ge \chi_0+1-1/\lambda,\qquad
 y_0=(\chi_0-\eta)/\chi,\qquad h_i=\min(F_i,y_0d_i).
$$
Use $\xi_i=R+\eta d_i+\chi h_i$. In fact
$$
        \min(\chi_0d_i,\eta d_i+\chi F_i)\ge x_i-d_i+F_i/(2\sigma).
$$
For the first term use $F_i\le d_i-2\sigma x_i$, for the second use $x_i\le Pd_i-F_i/\lambda$. This verifies (10). The comparison for two light supports uses $\chi_0$ in place of $\chi$ since $\xi_i\le R+\chi_0 a$. In (12)–(15) replace $e_*$ by $(j\chi-1/\lambda)_+$, which is again an upper bound on the coefficient used there. In (20) replace both occurrences of $1+2\chi$ by $1+2\chi_0$, since $1+2\eta+2\chi y_0=1+2\chi_0$. Use the exact ratio for $y_0$ in the reasoning and round it upwards or downwards as required in the computation.

## 5. Two different bounds for the affected lists of a pair

Recall $U(s)$ from (18), and write $T(s)$ for the following upper bound on the individual debit $M_i/G_0$ when $s_i=s$.
$$
 T(s)=
 \begin{cases}
   \min(M,H+R+B(1-s^2))/G_0,&2\tau(1+1/G_0)\le1,\\
   M/G_0,&\text{otherwise}.
 \end{cases}
$$
The first line uses $Bs_i^2\le B+H+R-M_i$. The heavy list mass before flow losses is at least $U(s_i)-M_i/G_0$ by (18). Use
$$
                D_1=U(1)-T(1)-m_* .
$$
Indeed $U(s)-T(s)$ is nonincreasing. In the first case this follows by differentiating $U(s)+Bs^2/G_0$ between its breakpoints, using $g\ge B(1+1/G_0)$. In the second case use that $U$ itself is nonincreasing. Thus we may increase two weights to have sum of squares one while clipping each debit down to the new cap. None of the lower list bounds increases, and the total debit still does not exceed $M/G_0$.

In each interval $[l,v']$ on the larger weight, take
$$
 a_1=U(v'),\quad a_2=U(\sqrt{1-l^2}),\quad
 f=T(l),\quad f'=T(\sqrt{1-v'^2}),\quad m_0=M/G_0.
$$
An admissible product bound, before taking the least over intervals, is
$$
 \min\{(a_1-f-m_*)(a_2-m_0+f),\
                   (a_2-f'-m_*)(a_1-m_0+f')\}.                  \tag{24}
$$
The total debit and losses are at most $m_0+m_*$ and the two individual amounts are at most $f+m_*,f'+m_*$. Their capacities suffice to fill this total since $f+f'\ge m_0$, also checked with the rounded quantities. If a factor could be nonpositive at an extreme, use zero instead of a positive product claim. Otherwise increase the total to its upper bound and use concavity in the split between the two lists. The same argument applies with upper roundings of $m_0,f,f'$.

When two light indices are affected, the larger of their $h_i$ is $X_*$. The smaller is at most $\min(c_1,H-c_0,H/2)$ for a tested range $c_0\le X_*\le c_1$. Thus one list is bounded below by $\ell_0$ and the other by $\ell_0'$ given by replacing $c_1$ in that formula by this smaller upper bound. In (16) include the second light clique with probability $\alpha$ between $\ell_0/\ell_0'$ and 1. When only one is present, include it with probability 1. In the two-affected test make just the following changes.

* Add $1+\alpha$ instead of 2 in $L_2$ and subtract $1+\alpha^2$ instead of 2 in the count of crossing pairs.
* Bound the **weighted** affected deficit $d$ by $\min((1+\alpha)a,D)$, retaining the subtraction $d^2/2$ in the definition of $\Phi_2$. The term $\sum\pi_i(1-\pi_i)\delta_i$ from light groups remains nonpositive.
* Use (13) with this $d$. The unweighted affected deficit removed from the ordinary sum is at least $d$.

Each affected list has its probability times its mass at least $\ell_0$, so (17) is unchanged. The case of a pair with only one possible affected index uses the original (16).

## 6. Choosing the single point first among triggers with high credit

If any remaining heavy point $y$ has $A_y>b_0$ and its affected index is high, prescribe one with **maximum $A_y$ among those points**. Otherwise if the maximum remaining $A_y$ exceeds $b_0$, prescribe any maximizer as before. Use $b=A_y$ for the chosen point. In either case the other heavy lists still have initial mass at least $b$ by moving this point in the minimum partition, and all uses of the point's own credit are valid because $C(y)<A_y$. If neither case applies, use the pair argument unchanged.

This priority has a useful consequence. For a trigger $z'$ on the point's own list, with ordinary light index $i$, we have
$$
             n_i(z')\le\xi_i+b_T,\qquad
             b_T=\begin{cases}b'&a_0=1,\\ b_0&a_0=0.\end{cases}
$$
Here $a_0$ is the affected high flag of the prescribed point as in (19). Indeed a trigger has its own affected index $i$, so if that index is high for it, its credit there is below $A_{z'}\le b_T$ by the priority rule. If the index is not high for it, use $\sigma\le b_0$.

As in (15), let $\Delta_i$ be the excess of $n_i(y)$ above $\xi_i+\sigma$, or zero if negative. Use $\sum\Delta_i\le D'=a_1h'$ as in (19). Each own-list trigger at an ordinary index $i$ now has an available list of mass at least
$$
 U'-(1+2\eta)d_i-2\chi h_i-\Delta_i,\qquad
                    U'=1-2R-b_T-\sigma .
$$
Use this $U'$ for $F_0,d_0$ in (20), and take $v_0$ at least the new coefficient of $H-c_0$ there, computed with $1+2\chi_0$ as above. Besides $F_0\min(b',W_0)+v_0(H-c_0)$ we allow an additional loss
$$
 \max_{0\le d'\le a}
 \max\left\{
 \begin{aligned}
   &0,\\
   &\kappa' w(1-d'/a)((1+2\eta)d'-d_0+D'),\\
   &\kappa' w(1-d'/a)((1+2\chi_0)d'-d_0+D')-v_0 y_0 d'
 \end{aligned}
 \right\},                                                       \tag{25}
$$
where $\kappa'$ denotes the load multiplier called $\kappa$ in (20).

To prove (25), the bound at $i$ for loss above $F_0m_i^*$ is
$$
       \kappa' w(1-d_i/a)((1+2\eta)d_i+2\chi h_i-d_0+\Delta_i)_+.
$$
At zero extra contact it is at most $v_0 h_i$, by the proof of (20). The sum over $i$ is convex in the vector of extra contacts, so an upper bound results from considering the zero vector and vectors concentrating all of $D'$ at one index. Subtract $v_0 h_i$ at this index and use convexity in $h_i\in[0,y_0d_i]$. The two endpoints give the last two expressions in (25). For $U=\kappa'w,\ c>0,\ z'=d_0-D',\ v'\ge0$, the maximum of $U(1-d'/a)(cd'-z')-v'd'$ is nonpositive if $ca\le z'$. Otherwise an upper bound follows by completing the square,
$$
             -Uz'+\frac{(U(ac+z')-av')_+^2}{4Uac}.
$$
Use zero additional loss when $D'=0$. As in (20) take the smaller of the total bound and $m_*$ as the loss from the own list.

Finally, for the single point one can subtract $(qF-l)_+/F$ from $mq+L_1/F$ in the calculation of $p_h$. Indeed for the own list its contribution to $\sum(q_i-q)$ is at most $1-q$, while $L_1$ already uses $(F-l)_+$ before any weight loss. If $qF>l$, the difference is exactly the allowed subtraction and all flow losses may still be included.

## 7. Reproducing the check

The following uses the Python standard library. Keep assertions enabled.

~~~text
python -B ranked.py
python -B deletion.py
python -B sharper.py
python -B curved.py
python -B pressure.py
~~~

The last script contains the modified check from [joint payments](joint.md), so it does not call `joint.py`. Throughout, $S=600\,000\,000\,000$ in the code is the denominator for fixed point arithmetic. The search for valid sampling choices uses finite grids, while the input boxes for graph parameters cover real intervals.

* The initial intervals for $D_L$ have length $0.020$ in $[0,0.64]$, and $z$ starts in $[-0.2,0.64+R]$. At a recursive call the interval for $z$ is intersected with the admissible range rounded outwards. The use of $D_{\min}$, $D$ and $p_0$ is unchanged. Some coarse boxes pass directly to subdivision. The procedure either certifies both children at a bisection or fails.
* The check uses $\tau=\max(0.150,\sqrt{B/2})$ with the square root rounded up, and $g$ rounded up. In the proof one may always take the exact $g=B/(2\tau)$ and use its upper rounding in the lower bounds on list lengths and upper bounds on losses. The possible $\sigma$ in thousandths are $160,180,185,195,205,210$. Take $b_0=0.300$ or $2\sigma$. A successful choice on a box must handle both pairs and single vertices. In particular, the choice precedes any information from the payment procedure. The calculations of $\lambda,\eta,V$ and the repair bound are independent of $\sigma,b_0$.
* The repair inequality (8) of the earlier note is checked with 32, 96 or 192 intervals. For (22), the lower bound on $D_L$ is rounded down before evaluating the estimates for $\rho/d$. In (24) the program uses 48 or 200 intervals for the larger weight. For two affected lists the probability of including the second is rounded up. The denominator $y_0$ in the protection estimate uses one unit below its upward rounding, as does the subtraction involving $v_0y_0$ in (25).
* The check splits the range of $X_*$ for pairs. For single points it splits both that range and the interval of $b$ under fixed flags. Inequalities (16), (17) and the separate clique check are used with the modifications just described. All comparisons for finding independent representatives require strict success. The arithmetic does not test the graph arguments or establish their hypotheses.

## Reproduction

Run **python -B pressure.py** with assertions enabled. The complete run in increasing order of $h$ on 16 December passed all ten values $2\le h\le11$. Counting recursive checks, including boxes subsequently subdivided, the last cumulative row was

| Boxes tested | Repair bounds | Pair tests passed | Pair intervals | Single intervals | Protected successes | Fine checks |
|---:|---:|---:|---:|---:|---:|---:|
| 18,923 | 15,434 | 11,408 | 576,814 | 425,875 | 19,214 | 0 |

The smallest slack recorded by the final scoring checks was at least $1438/600000000000$. This is a lower bound on the recorded comparisons only. The [program output](development/pressure_run.txt) gives the running totals. The proof additionally uses the earlier estimates, including the separate [ranked calculation](ranked.md) and [partition bounds](curved.md).
