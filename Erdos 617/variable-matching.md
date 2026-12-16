# Matching with a variable number of deletions

**Research draft, 16 December 2026.** This strengthens [the previous deletion test](finite-extra.md). We keep the notation $w=r-1$, $W_*$ for the lower bound on missing pairs on $r$ points, $B(a)=\binom a2$ and $T(a,k)$ for the minimum number of edges in a graph of order $a$ and independence number at most $k$.

Fix a nonlight index $e$. Take $Y$ consisting of $C_e$ and exactly $z_e$ marked doubles and $N=(c_e-z_e-h_e)_+$ ordinary doubles assigned at $e$. Thus $|Y|=r+b$ for $b=N+z_e-d_e-1$. Skip the test when $b<0$. Use the same group caps $g_i$ as before. Each group contains the selected doubles with partner $i$, with disjoint groups for different partners. We can allow assignments at the light rows, since the light-label argument in this test uses only their private cliques.

## A choice for each partner

For each nonlight partner $i$ with $g_i>0$, choose an integer $0\le u_i\le g_i$. Require $\sum u_i\le b$. Write $P_i$ for the upper bound on all the misses of the $c_i$ assignments at $i$ in their own private clique. Put $v=u_i+1$, $m'=c_i+2v$, and
$$
 F=\max\big(w(m'-d_i-1),W_*{\bf1}_{m'>d_i}\big).
$$
Take a threshold
$$
       Q_i=\left\lfloor\frac{F-1-P_i-B(m')+T(m',k)}{v}\right\rfloor-(w-d_i).
$$
At $u_i=g_i$ one may instead take $Q_i=w$. Require $Q_i\ge1$. If a choice gives a threshold no larger than one at a smaller choice of $u_i$, it can be skipped.

Label the missing pairs of $Y$ as in [the previous test](finite-extra.md). The matching number of pairs labeled $i$ is at most $u_i$. For $u_i=g_i$ this is immediate because each such pair meets the partner group. Otherwise a matching of size $v$ gives $m'$ points by adjoining its endpoints to all the assignments at $i$. They are disjoint since all assignments in $Y$ were made to $e$. Together with $C_i$ they require at least $F$ missing pairs. There are at most $P_i+v(w-d_i+Q_i)$ missing pairs to $C_i$ and at most $B(m')-T(m',k)$ among the $m'$ points, too few by the definition of $Q_i$.

## Restricting deletions to the group

For each nonlight partner $i$ there exists a deletion of $z_i'$ points **from its group**, $0\le z_i'\le u_i$, leaving at most
$$
                  \max(2u_i+1,g_i)(u_i-z_i')
$$
pairs with that label. Indeed by Tutte–Berge delete $a_i\le u_i$ arbitrary points leaving at most $(2u_i+1)(u_i-a_i)$ pairs, as in [the one-row bound](one-row.md). Put back all deleted points outside the group. Each restored point contributes at most $g_i$ pairs with that label. This proves the assertion. The group deletions are disjoint, and leave the whole of $C_e$ intact.

Let $U=\sum u_i$, $R=\max_{i:u_i>0}\max(2u_i+1,g_i)$, with empty maximum zero. For each possible total $z$ of deletions, $0\le z\le\min(U,N)$, the remaining order is $s=r+b-z$. Allow $R(U-z)$ pairs with nonlight labels. Add the allowances from the previous test for unlabeled pairs and wide labels, replacing the ordinary total by $N-z$ while retaining the original individual group caps. Call the resulting allowance $M$. Add the earlier upper estimate for the light labels with threshold three. Require at least $\max(W_*,w(s-r))$ missing pairs and, if $z>0$, at least
$$
 w(s+1-r)-s+w-d_e-\max_{i:u_i>0}\min(1+\lfloor\sqrt{1+d_e d_i}\rfloor,w-d_e-1,w-d_i-1).
$$
For the last estimate restore one deleted double. A choice of the $u_i$ which fails the required bounds at every $z$ excludes the trace.

## A bound for four light labels

Suppose $w\ge23$, $W_*\ge7$, $M=0$ and no more than four light partner groups are possible. Require that there be no remaining ordinary doubles or that all their possible partner thresholds be at least four. Then there are at most ten remaining missing pairs. With $n\le3$ available light groups the bound is $2n$.

To prove this, give each pair a single light label of list size at most two whenever this is possible. If it involves a nonlight partner as well as a light one, the nonlight list must have size at least five. Otherwise the pair could be labeled at the nonlight partner, and we give such labels first before any deletions. The light list then has size at most two by $ab\le a+2b+1$, with $a$ the light list size. In the case of two light partners, [the short-list inequality](skipped.md) shows that if neither list has size at most two, both have size three. In this case give the pair both labels with weight one half each. This rule can be fixed before the deletions. Only pairs surviving the deletions are counted here.

For each light label its pairs form a star. Consider a label occurring on $t>0$ pairs, $l$ of which have both labels, and let $f$ count all missing pairs among its $t$ leaves. The sum of contacts at this label's private clique from its center and all leaves is at most $w+t+f$. Counting the center $t-1$ extra times costs at most $(t-1)(w-7)$. Comparing with the lower bound $tw-2t-l$ gives
$$
                       f\ge4t-7-l .
$$
For $t\le2$ the weight of this label is at most two. At $t=3$ one needs $l\ge2$ since $f\le3$, and at $t=4$ one needs $l\ge3$ since $f\le6$.

If $t\ge5$ the other at most three light centers cover the missing pairs among the leaves, so $f\le3t-6$. Thus $l\ge t-1\ge4$. One other label occurs on two pairs from this star and must share its center. Then only two centers can cover pairs among the leaves, so $f\le2t-3<3t-7$, impossible. The weight $t-l/2$ is therefore at most $5/2$ per label. With at most three labels, even $t=4$ is impossible. Indeed $l\ge3$ forces a repeated other label, leaving at most one center to cover the leaf pairs, giving $f\le3<5$. This proves the bounds.

## Restoring discarded points

We can also allow $b<0$ and $\sum u_i>b$ by including a test on the full set of assignments. Continue to assume $c_e>d_e$. At each deleted count $z$ let $t=N+z_e-z$ be the count of retained assignments, so $s=w-d_e+t$. Use the earlier lower bound $\max(W_*,w(s-r))$ only when $s\ge r$, and take zero in its place otherwise. In all cases use
$$
            W(Y')\ge \max(W_*,w(c_e-d_e-1))-B(c_e)+B(t)-P_e .
$$
Indeed restoring all assignments at $e$ adds at most $P_e$ missing pairs with $C_e$, and at most $B(c_e)-B(t)$ other missing pairs. When $b\ge0$ one can restore just the $z$ removed doubles and use the bound
$$
         W(Y')\ge \max(W_*,wb)-B(t+z)+B(t)-z p_{\max},
$$
where $p_{\max}$ is the largest single miss bound at a partner with $u_i>0$. The corresponding term for restoring a single double still applies when it gives a positive lower bound. Taking any subset of possible choices for the $u_i$ is sufficient as long as a successful choice is checked at **every** allowed deleted count.

For example let $r=28,\ W_*=10,\ d_e=10,\ c_e=16,\ z_e=5,\ h_e=4,\ P_e\le43$. Here $N=7,\ b=1$. At $z=2$ the remaining order is only 27, but the first bound still gives $W(Y')\ge135-120+45-43=17$. This permits matching tests allowing both of two nonlight partners to use a deletion.

## Accounting for the missing pairs already in the partner row

Suppose $M_i$ is an upper bound on the total number of missing pairs in $C_i$ together with the $c_i$ assignments. Use, for example, the sum of the separate bounds on the marks and on the additional pairs from [the group calculations](finite-extra.md). For a proposed matching of size $v$ the $2v$ endpoints span at least $T(2v,k)$ edges. The old assignments may miss all the new endpoints. Therefore an upper bound for all missing pairs after adjoining the endpoints is
$$
 v(w-d_i+Q_i)+ M_i + B(c_i+2v)-B(c_i)-T(2v,k).
$$
In the formula for $Q_i$ one may consequently replace $P_i+B(m')-T(m',k)$ by
$$
 \min\{P_i+B(m')-T(m',k),\, M_i+B(m')-B(c_i)-T(2v,k)\}.
$$
This only increases the threshold. It uses the group bound even when $c_i\le d_i$. Before the group bounds are available one uses only the original expression.
