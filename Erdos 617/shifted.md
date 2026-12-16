# Subtracting a baseline from the fractional cover

**Research draft, 16 December 2026.** Use the notation of [the finite count](finite-counts.md). Charge the doubles by (9) of that note with no protected private members. Charge each other visitor just its excess. The sum of the charges over all rows is at most $E'$.

Fix a row $i$ and abbreviate $v=v_i$, $d=d_i$, $t=c_i$, $h=h_i$, $z=z_i$ and $L=(w-d+\gamma-2a)_+$. For an assigned visitor $y$, let $p_y$ count its misses in the private clique, $e^*_y$ be its charge and $b_y=e_y^*+p_y$. Each missing pair of visitors has combined weight at least $L$.

## Individual bounds

Consider first a double assigned here with partner $j$. Its opposite misses $q_y$ satisfy one of two alternatives.

* If $q_y\ge S_j$, where $S_j=f_j-c_j$, the charge is at least $v$ by the transfer argument. Indeed the $q_y$ missed private members each pay at least $(v-e_y)_+$ above their baseline by the two-pivot exchange.
* Otherwise $q_y\le S_j-1$, so $b_y\ge w-d-d_j-a-S_j+1$ by counting its neighbors in the two cliques.

Use as lower bound $b_D$ on $b_y$ for ordinary doubles the minimum of $v$ and the nonnegative parts of the last bounds over possible nonlight partners. Only consider $j$ with $S_j>0$ and $2a+v_i+v_j>\gamma$. For marked doubles $d_j=0$, $p_y\le1$ and $q_y\ge W_*$. Use as a lower bound $b_M$ on the **charge** the smaller of $v$ and the nonnegative parts of $w-d-a-S_j$ for light partners with $S_j>W_*$. The minimum of $v$ with an empty set of other bounds means $v$.

Let $P$ bound $\sum_y p_y$ and $P_D$ bound that sum over all assigned doubles, including the marks. In the group test used in [the extra constraints](finite-extra.md), retain a separate maximum for the number of marks plus the sum of ordinary double misses. This is a valid $P_D$ because the enumeration over the possible shapes includes the actual one. One can always omit this refinement by taking $P_D\ge P$.

## Subtracting a common weight

Write $B(s)=\binom{s}{2}$. For $m=\sum_y p_y$ put
$$
        R=\begin{cases}\max(W_*,w(t-d-1)) & t>d,\\ 0 & t\le d,\end{cases}
        \qquad Z=(R-m)_+ .
$$
There must be at least $Z$ missing pairs among the $t$ assigned points. For $Z\ge0$ write $H(t,Z)$ for the smallest $0\le u\le t$ such that
$$
               \max\{ B(u),B(t)-B(t-\lfloor u/2\rfloor)\}\ge Z.
$$
If $Z>B(t)$ the configuration is impossible.

For each integer $0\le b\le\min(v,\lfloor L/2\rfloor)$ use
$$
\begin{aligned}
 \sum_y e^*_y \ \ge\ &z\min(b,b_M)+(t-z-h)_+\min(b,b_D)\\
 &+\min(b,(m-P_D)_+)
 +\left\lceil \frac{H(t,Z)(L-2b)}{2}\right\rceil -m .
\end{aligned}
$$
Indeed split $b_y=\min(b,b_y)+(b_y-b)_+$. The first two terms pay for the guaranteed numbers of doubles of the two types. Among all other assignments the misses sum to at least $(m-P_D)_+$. Truncating each at $b$ leaves at least the third term in total. On every missing pair the two remaining weights sum to at least $L-2b$, giving the fourth term by the fractional cover estimate (6) in [the finite count](finite-counts.md). To justify the rounding take the integer weight
$$
             p_y+\max\{e_y,\ b_D-p_y\}
$$
on an ordinary double and $p_y+\max\{e_y,b_M\}$ on a mark. Use $p_y+e_y$ for the other assignments. These weights are at most the original weights, satisfy the same individual bounds and preserve every missing-pair inequality. This justifies the ceiling.

The expression is nonincreasing in $m$, so use $m=P$. Include also the bound $z b_M$ when taking the largest result at this row. The sum of the resulting row bounds is at most $E'$.

## An example at 29 colors

At $k=6$, $n=174$, $a=1$, $\gamma=2$ consider
$$
 d=(0,0,0,1,7,7),\quad v=(0,0,3,4,5,5),\quad
 c=(0,0,0,1,10,10).
$$
The last two rows each have three marks and support surplus one. For either take $P=30$ and $P_D=19$. Both individual bounds there are 5. We have $Z=56-30=26$ and $H(10,26)=8$. Taking $b=5$ gives
$$
              3\cdot5+6\cdot5+5+4\cdot11-30=64 .
$$
The fourth row, having one ordinary double with at most three misses, has charge at least $4-3=1$. Thus the charges total at least $129$ while $E'=128$. This calculation is conditional on the indicated miss bounds, which can be checked independently by the group tests.
