# Covering missing pairs after discarding larger supports

**Research draft, 16 December 2026.** This strengthens the [partial-row matching argument](adaptive.md). It uses the [bound on short lists](skipped.md) in two ways. First, a pair with two affected indices can be assigned to a light target or a nonlight target using thresholds substantially below the product bound. Second, the pairs given a light label share a single endpoint. Keeping a few of these endpoints lets one discard more visitors before the matching argument.

Use the [finite notation](finite-proof.md). We have $kr+x$ points of independence number at most $k$ in a specified color, $k$ independent pivots, their private cliques $C_i$ of sizes $w-d_i$, and the remaining $m$ visitors. Here $w=r-1\ge19$. Assume
$$
     W(U)\ge w(|U|-r),\qquad W(U)\ge W_*\text{ for }|U|\ge r,
$$
where $W(U)$ counts missing pairs in the specified color. A light index has $d_i=0$. We write $B(t)=\binom t2$ and use $T(n,k)$ for the minimum number of edges on $n$ vertices with independence number at most $k$.

## A matching criterion

Set aside one exceptional pivot $e$. At every other index $i$, take $c_i\le d_i+1$ visitors $X_i$, disjoint between indices. Write
$$
    u_i=d_i+1-c_i,\qquad t_i=u_i+1 .
$$
Let $P_i$ bound the number of missing pairs between $X_i$ and $C_i$. After removing the $C_i\cup X_i$ for all nonexceptional indices, discard at most $x+D$ more points so that the remaining set $Y$ consists of $C_e$ and doubles having pivot $e$ in their support. We have
$$
                   |Y|\ge r+\sum_{i\ne e}u_i-D .
$$
For instance take the initial assignments at each nonexceptional index. If $e$ receives $c_e$ visitors of total support surplus $h_e$, of which $z_e$ are marked doubles, we can take $D=\min(h_e,c_e-z_e)-x$. Indeed each support above two accounts for at least one unit of surplus.

Choose nonnegative integer thresholds
$$
 S_i\le \left\lfloor
       \frac{w-1-P_i-B(c_i)+T(c_i+2t_i,k)}{t_i}
                   \right\rfloor-d_i-3.                            \tag{1}
$$
For each distinct pair of nonexceptional indices require either
$$
                 (S_i+1)(S_j+1)> w+d_i d_j
$$
or, in some order, $d_i=0,\ S_i\ge3,\ S_j\ge2$.

A missing pair in $Y$ affects at most two nonexceptional indices, those on its supports. Keeping all unaffected pivots other than $e$, independent representatives from the affected cliques avoiding the pair would give $k+1$ independent points. Thus in the case of one index its list is empty. In the case of two indices the two lists are completely joined. If their sizes are $a,b$, the cut bound gives $ab\le w+d_i d_j$. When $d_i=0$, apply the missing-pair bound to $C_i$, the second list and the two endpoints. Exactly as in [the short-list calculation](skipped.md), we have $ab\le a+2b+1$, independently of $d_j$. This rules out $a\ge4,\ b\ge3$. Consequently we may give every missing pair a label $i$ with list size at most $S_i$.

By (3) in [the matching argument](adaptive.md), (1) rules out a matching of size $t_i$ in the graph of pairs with label $i$. The Tutte–Berge formula therefore lets us delete $u_i-j_i$ points for some $0\le j_i\le u_i$, leaving at most $(2u_i+1)j_i$ such pairs. If $D\le0$ and $2u_i+1<w$ everywhere, this already gives a contradiction, since $W_*\ge1$.

## Keeping some centers

Let $n$ be the number of nonexceptional indices with $d_i=c_i=0$. Call them the unused light indices, and require $S_i\le3$ at each. Each has $u_i=1$. The pairs with any given such label form a star, possibly empty. Indeed the matching argument excludes disjoint edges. A triangle would send at least $3(w-3)/2>w+3$ contacts to this light clique, contradicting the bound on missing pairs for the clique together with the triangle.

For the other nonexceptional indices apply the Tutte–Berge deletions. For each possible $j=\sum j_i$, write
$$
         R_j=\max_{\sum j_i=j}\sum (2u_i+1)j_i ,
         \qquad 0\le j_i\le u_i ,
$$
with these sums restricted to the other indices. Suppose $1\le D\le n$ and $W_*>4$. Choose an integer $s$ with $D\le s\le n$ and delete the centers for all but $s$ unused light labels. The remaining set $Y'$ has at least $r+j+s-D$ points. Let $Z$ be the set of distinct retained centers which still occur in $Y'$. Its size is at most $s$. All missing pairs outside $Z$ in $Y'$ have one of the other labels, hence there are at most $R_j$ of them.

For a single retained star consider its center $y$ and the $t$ leaves outside $Z$. Every such pair sends at least $w-3$ contacts to its target. The center sends at most $w-W_*$ since it is outside a clique of size $w$. By the missing-pair bound the $t+1$ points together send at most $w+t+R_j$ contacts. Thus for $t\ge1$,
$$
         t(w-3)\le w+t+R_j+(t-1)(w-W_*),
    \qquad
         t\le\left\lfloor\frac{W_*+R_j}{W_*-4}\right\rfloor .
$$
This last bound holds for $t=0$ too. In particular the following strict inequalities for **one** choice of $s$ and every possible $j$ rule out the configuration.
$$
 R_j+B(s)+s\left\lfloor\frac{W_*+R_j}{W_*-4}\right\rfloor
      <\max\big(W_*,w(j+s-D)\big).                                \tag{2}
$$
Indeed the left side bounds $W(Y')$ from above and the right side bounds it from below. The $B(s)$ covers center-to-center pairs even if centers serve several labels. For $W_*\ge8$ one may reduce the left side to at most $R_j+2s$, and for $W_*\ge10$ to at most $R_j+s$. These follow by the three-edge and two-edge star inequalities in [the short-list calculation](skipped.md), without splitting the labels fractionally.

For example, at $w=24,\ W_*=6$, take three unused light indices, two other nonexceptional indices with $u_i=1$, and $D=1$. With $s=2$ the lower bounds are $24,48,72$ for $j=0,1,2$, whereas the upper bounds are $7,12,19$. Thus the criterion works if (1) and the list conditions are met, even though the original matching argument would need one more point.

## Counting all partner types together

In the initial assignment by least miss count, a marked double is one with a light partner. Assume $W_*\ge3$. At a nonlight index $i$ write $c,h,z$ for the number of visitors assigned there, their total support surplus and the number of marked doubles among them. For a nonlight partner $j\ne i$, put $N_{ij}=\max(0,f_i+f_j-m-H)$, where $f_i$ counts visitors meeting pivot $i$, and $H$ is the total support surplus. At least $N_{ij}$ doubles have these two supports, by inclusion-exclusion. The number $g_j$ among them assigned to $i$ satisfies
$$
       \max(0,N_{ij}-c_j+z_j+[h_j>0])\le g_j
       \le\min(f_j-c_j,c-z-[h>0]).
$$
Indeed at most $c_j-z_j-[h_j>0]$ can be assigned in reverse, and the upper bounds count unused incidences and available ordinary doubles. Pivots forbidden to share a visitor have $g_j=0$.

Use the [opposite-direction estimate](oriented.md) with groups of one to three and [the averaging inequalities](twenty-four.md) on the $g_j$ doubles. At least $\max(0,N_{ij}-g_j)$ reverse doubles are available. Let $A_j$ bound the total misses of this group in $C_i$, and $Q_j$ bound those misses plus all missing pairs internal to the group. For $A_j$ one may take the earlier group bound and, from a bound $U_t$ on the combined quantity for each $t$-subset, the upper bound $\lfloor g_jU_t/t\rfloor$, by discarding the internal term and averaging.

Enumerate the support sizes of the other $c-z-\sum_j g_j$ visitors, all at least three, with surplus summing to $h$. Write $L$ for the sum of their miss bounds from the finite argument. The total misses of the row's assignments in $C_i$ are at most
$$
                    z+L+\sum_j A_j .
$$
This gives $P_i$ in (1) after maximizing over allowed choices. If $M_i$ denotes the number of missing pairs on $C_i$ together with its marked doubles, then
$$
 W(C_i\cup X_i)\le M_i+
             L+B(c)-B(z)+\sum_j\big(Q_j-B(g_j)\big).              \tag{3}
$$
The pairs between different visitor groups have been included at full cost. Maximize the terms after $M_i$ independently of the first bound. Now $M_i\le z+B(z)$, and the sum of all these $M_i$ over nonlight rows is controlled by [the simultaneous bound](skipped.md). Compare with $W(C_i\cup X_i)\ge\max(W_*,w(c-d_i-1))$ whenever $c>d_i$, summing the positive shortfalls in (3) across rows.

These are conditional exclusions, separate from checking the finite enumeration.

## Two nonlight partners

There is a further variant when exactly two nonlight indices $A,B$ are outside the exceptional index and all $n$ light indices are unused. Suppose $w\ge22$, $W_*>4$, and (1) permits $S_A\ge2,\ S_B\ge1$. We do not require the product condition on these two indices. Write $g=f_A-c_A,\ h=f_B-c_B$ for upper bounds on the numbers of doubles remaining in $Y$ with those partners.

Leave pairs between the two types of doubles without a label. There are at most $gh$ such pairs. Give all other missing pairs labels as before. With only one affected index the list is empty. For two light indices, or a light index and $A$, we can use a light threshold of three. For a light index and $B$ use five, since $ab\le a+2b+1$ is impossible for $a\ge6,\ b\ge2$. Even at threshold five the light labels give stars. Two disjoint pairs would require $2(w-5)>w+6$ contacts and a triangle would require $3(w-5)/2>w+3$. Both inequalities hold.

Delete only the Tutte–Berge sets at $A,B$. As before write $j$ for the remaining sum of slots and bound the number of pairs bearing those two labels by $R_j$. The coarser $R_j=(2\max(u_A,u_B)+1)j$ also works. Write $Z$ for the at most $n$ light centers. At light index $i$, if its center is a double with partner $B$, every leaf must be a double with partner $i$. This gives at most $f_i$ leaves. Otherwise set aside all leaves in $Z$ and all those with partner $B$. The remaining leaves form pairs with the center at threshold three, and among themselves they have at most $R_j$ missing pairs because neither a light label nor an unlabeled pair can occur there. Thus the number of these leaves is at most $\lfloor(W_*+R_j)/(W_*-4)\rfloor$.

It follows that a contradiction results if for every $0\le j\le u_A+u_B$
$$
 R_j+B(n)+gh+\sum_{i\ {\rm light}}
          \max\left(f_i,\ h+\left\lfloor\frac{W_*+R_j}{W_*-4}\right\rfloor\right)
     <\max(W_*,w(n+j-D)).
$$
For example, with $w=24,\ n=4,\ W_*=6,\ D=1$, $g=3,\ h=7$, each $f_i\le4$ at light indices, and $u_A=1,\ u_B=0$, the left side is bounded by 67 and 74 for $j=0,1$, respectively. The two required lower bounds are 72 and 96.

