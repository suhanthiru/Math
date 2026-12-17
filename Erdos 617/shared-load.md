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
