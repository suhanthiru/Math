# Repair and losses charged to the same light row

**Research note, 17 December 2026.** This gives a further necessary inequality in the uniform argument. Use the normalization of [joint payments](joint.md), with $H_i=F_i$ as in [the light-row bound](pressure.md). Use the ordinary payment procedure, without the optional prepayments in [screening](screening.md).

## One row

Let $Q=J_0$ be as in (4) of the joint note, $V<Q$, and $0<J\le Q$ as in (12). Set
$$
 e_i=(p_i-m_i/Q)_+,\qquad \omega=\beta(1-V/Q),\qquad
 q=J(1-V/Q),\qquad C=V(Q-J).
$$
Here $q$ is a coefficient in the loss bound and is unrelated to the later sampling choice. Recall that $p_i$ is computed before prescribing any points. For every light row
$$
                e_i\le\omega,\qquad F_i\ge VQ e_i.                 \tag{1}
$$
Indeed, when $e_i>0$ take a trigger subset $T$ attaining $p_i=t/l$ with mass $t$ and original list union of mass $l>V$. Then $l<Q$ and $e_i\le p_i(1-l/Q)$. Adjoining $T$ to the enlarged light row gives $F_i\ge t(Q-l)\ge lQe_i$ as in Section 3 of the light-row bound.

At an ordinary index route the available triggers after prescription as in (12)–(15) of the joint note. Write $L_i^0$ for the minimum mass lost at per-point capacity $f_i=m_i/J_i$, or at any increased capacity. Let $L_i=(L_i^0-f_i\Delta_i)_+$. Then
$$
                  F_i\ge qL_i+C e_i.                              \tag{2}
$$

It suffices to prove (2) for the original capacity. Suppose $L_i>0$ and choose an available subset $A$ attaining the flow deficiency. If $b$ is its mass and $l'$ the mass of its remaining list union, put $l''=l'+\Delta_i$. Then
$$
 L_i=b-f_i l'',\qquad 0\le l''<J_i,\qquad
       b(J_i-l'')\ge J_iL_i
$$
by $b\le m_i=f_iJ_i$. The original list of each of these triggers has mass at most $l''+j(\xi_i+\sigma)$. Adjoining $A$ gives $F_i\ge J_iL_i$ as in the joint note. This handles the case $e_i=0$, and (1) handles the case $L_i=0$.

Now adjoin $T\cup A$. Allow all misses between arrivals and assignments and all among arrivals. Since their combined mass is at most $m_i$, each unit of arrival mass contributes at least $1-x_i-(m_i+\rho)/2$ less its original list mass. This first term is at least $Q$, and also at least $J_i+j(\xi_i+\sigma)$. Use the first bound on $T$ and the second on $A\setminus T$. It follows that
$$
 \begin{aligned}
 F_i&\ge t(Q-l)+(b-t)_+(J_i-l'')\\
    &\ge t(Q-l)+J(L_i-t)_+ .
 \end{aligned}
$$
The second inequality follows from $b(J_i-l'')\ge J_i L_i$.

If $l\ge Q-J$, use $F_i\ge JL_i$ with weight $1-V/Q$ and $F_i\ge lQe_i$ with weight $V/Q$. Otherwise $V<l<Q-J$. Using $q\le J$,
$$
 F_i-q L_i\ge t(Q-l-q)
       \ge lQ\left(1-\frac q{Q-l}\right)e_i .
$$
The coefficient is concave in $l$ on $[V,Q-J]$, with value $C$ at both endpoints. This proves (2).

## Consequence for the scalar check

Keep the actual sum $p=\sum_i p_i$ or a closed interval for it. Use its upper endpoint in (4), (6) and (8) of the joint note and its lower endpoint $p_-$ in
$$
                         E_0=(p_--W_0/Q)_+ .
$$
Then $\sum e_i\ge E_0$. If $X_*$ is the largest $h_i$ on an affected row, take $X_*=0$ if there is none. We obtain
$$
 \begin{aligned}
 X_*&\le H-VQ(E_0-\omega)_+,\\
 \sum_{\rm ordinary} L_i^0
 &\le \min\left\{W_0,\
         r_*\sum_{\rm ordinary}\Delta_i+
         \min\left(\frac{H-X_*}{J_L},\
                    \frac{H-C E_0-(X_*-C\omega)_+}{q}\right)\right\}.
 \end{aligned}                                                     \tag{3}
$$
For the first line use $F_i\ge h_i$ on a maximizing affected row and (1) elsewhere. For the second line sum (2), using zero loss on every nonordinary row. The maximizing affected row contributes at least $(X_*-C\omega)_+$ beyond $C e_i$. Combine with (15) of the joint note. The proof also covers an exempt light row, which contributes (1) with no required flow. The same bounds apply after the protected-list augmentation because increased capacity permits at least the old maximum routed mass.

The usefulness of (3) is that large pre-prescription loads can increase the bound on the cost of the repair, but now reduce the simultaneous allowance for failed replacements. This note records a graph inequality. The earlier verified numerical range in the light-row bound does not depend on it.

## Direct assignment and protection of a prescribed point

In fact the preceding bounds hold with a simpler rule for the ordinary rows, giving another saving when $E_0$ is large. This does not change the first random repair.

Fix an ordinary light index $i$. For each trigger $y$ at this index write $r_y$ for the original list mass, $s_y$ for the available mass after prescription, and
$$
 Q_i=1-x_i-(m_i+\rho)/2,\quad
 D_y=(Q_i-r_y)_+,\qquad c_y=(1/r_y-1/Q)_+ .
$$
The letter $Q_i$ in this paragraph is local. It does not denote a credit threshold. Adjoin to the enlarged light row the triggers with $D_y>0$. The clique and assignment count used in (1), now using each individual list size and the bound $m_i$ on added mass, gives
$$
             F_i\ge\int D_y,\qquad e_i\le\int c_y.                \tag{4}
$$
For the second estimate a subset of mass $t$ with list union of mass $l$ has $t/l\le\int_T 1/r_y$. Subtract $m_i/Q$ and keep only positive terms. Also $Q_i\ge Q$ and $Q_i\ge J_i+j(\xi_i+\sigma)$.

For every available trigger retain the fraction $\min(1,s_y/J_i)$ and use a uniform draw on its available list for its replacement, ignoring zero retained weight. This contributes at most $\rho/J_i$ to the load at any point, so (12) is valid. If $v_y$ is the fraction lost, using zero for unavailable triggers, put $v'_y=(v_y-\Delta_i/J_i)_+$. Then
$$
    v'_y\le\min(1,D_y/J_i),\qquad
    v_y\le v'_y+\Delta_i/J_i,\qquad
    D_y\ge q v'_y+C c_y.                                         \tag{5}
$$
For the first inequality use $s_y\ge r_y-j(\xi_i+\sigma)-\Delta_i$. For the last, when $r_y\ge Q-J$ use $Cc_y\le (V/Q)D_y$ and $qv'_y\le (1-V/Q)D_y$. When $V<r_y<Q-J$ use $D_y-qv'_y\ge Q-r_y-q$ and the same concavity proof as for (2). Thus (1)–(3) hold using $\int v_y$ for the loss. Indeed first integrate (5), and use $\int v'_y\le\min(m_i,F_i/J_i)$ to recover also the $J_L$ comparison of (14)–(15) of the joint note.

For any set of ordinary triggers $U$ whose original lists have mass at least $l_*>V$, the sharper simultaneous bound
$$
       \sum_{\rm ordinary}\int_U v_y
       \le r_*\sum_{\rm ordinary}\Delta_i+
          \frac{H-VQ E_0-(X_*-VQ\omega)_+}
               {J(1-V/l_*)}                                    \tag{6}
$$
holds. In fact $D_y-VQ c_y\ge0$ always, and it is at least $(1-V/l_*)D_y$ on $U$. Use (4), (5) and take the maximizing affected row out as in (3). In this use the coefficient is $VQ$, even for the reserve at the affected row.

For a single point take the priority rule of Section 6 in [the light-row bound](pressure.md). Put $U$ equal to the triggers on the own list. The lower bound on their **original** list masses here is
$$
                 l_*=1-R-Pa_*-\chi h_{\rm ord}-b_T,\qquad
 h_{\rm ord}=\min\{y_0a_*, H-X_*,
                        H-VQ(E_0-\omega)_+\} .
$$
Indeed each such trigger sees at most $\xi_i+b_T$ by priority, and the first line of (3) applies to the maximum over all indices as well. Thus (6) can be used as an additional upper bound for the own-list loss whenever $l_*>V$. An increase of the individual load bound for own-list triggers, replacing $1/J_i$ by $\max(1/J_i,\kappa')$, only increases their retained fractions. This also recovers (25) of the light-row bound with the direct assignment.

The draw rule allows a further estimate. If a trigger in heavy row $j$ is counted in the sampling comparison with heavy factor $q_j\le1$, its weighted contribution to the ordinary load is at most $q_j\rho/J_i$. Thus one can substitute a weighted trigger mass in (12) after choosing the sampling factors. For the direct argument without this improvement the original bounds suffice.
