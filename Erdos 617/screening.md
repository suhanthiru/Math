# Paying for all the triggers of a light index

**Research notes, 16 December 2026.** This is a refinement of the [light-row argument](pressure.md) and [joint accounting](joint.md). All counts are normalized as there. The lemmas are independent of the verification runs in those notes.

## Discarding an index from the search for a heavy pair

Let $x=Pa$ and suppose
$$
             K=\frac{x+a+R}{2\sigma}<1,\qquad
             c=\frac{1-K}{1+M/G_0}.
$$
Call a light index $i$ removable if its final trigger mass $m_i$ is at most $c F_i$. For each such index pay in advance for the following missing pairs, giving each pair only one payment even if several rules apply.

* Every missing pair in a heavy row with one endpoint a trigger at $i$.
* Every missing pair in a light row $j\ne i$ affecting $i$ that satisfies (11) of [joint accounting](joint.md) there.

The first set costs at most $m_i(1+M/G_0)$, since every heavy row has mass at most $1+M/G_0$. For the second set, a pair affecting $i$ must contain a double with light partners $j$ and $i$, assigned to $j$. Such a double misses mass at most $a+R$ in its private clique and at most $x$ among all assignments at $j$. Every other point is incident with pair mass at most $x$, since all its corresponding partners are assignments at its own light index. The accounting lemma of that note shows that the cost is at most $KF_i$. Indeed give the pairs weights $1/K$. The endpoint probability at each point, obtained by dividing its weighted incidence mass by $2\sigma$, is at most one. The same strict contradiction by scaling applies because the contact inequality (11) is unchanged and $b_0\le2\sigma$. Therefore both charges together fit inside $F_i$.

Perform the remaining payment procedure on the unpaid pairs only. Ignore all credits from removable indices, and demand no further payments from them. The total amount payable in all rows is still strictly below the total demand. At a heavy index whose effective budget was reduced as in Section 4 of [the light-row argument](pressure.md), every charge still goes to a pair outside the paying row, and all pairs are still counted only once.

At termination, the single point of high remaining degree must be in a heavy row and cannot be a trigger at any removable index. The same holds for both endpoints of a prescribed heavy pair. A prescribed light pair might affect a removable index but then (11) fails there by prepayment. The proof excluding two affected light indices in this case continues to hold. In particular, the upper bound on $X_*$ for a heavy prescription can be sharpened to
$$
                 X_*\le \frac{y_0 a}{1+c y_0a/w}.
$$
In fact each affected index then satisfies $h_i\le y_0d_i$ and $c h_i\le m_i\le w(1-d_i/a)$. The earlier bound on $X_*$ is retained for a prescribed light pair.

At an ordinary removable index there is no contact bound for the prescribed points. Discard all triggers there from the required heavy lists. This loses at most $c F_i\le F_i/J_L$ as $0<J_L\le1$, exactly within the allowance in (15) of the joint note. None of these points survives on the own list of a prescribed single point because it consists of endpoints of still-unpaid pairs. Thus the additional protection of that list continues to apply. After the discards, such a pivot can always be kept since it avoids every remaining selection and was ordinary.

## A saving when some trigger mass is lost

The following lemma uses the pair procedure without prepayments. It can be combined with the preceding refinement by applying the local result only at nonremovable ordinary indices, as specified below.

Prescribe a pair. At a given ordinary light index write $m=m_i$, $d=d_i$, $x'=x_i$, $F'=F_i$, $h'=h_i$ and $f=m/J_i$ as in (12) of [joint accounting](joint.md). Only route triggers in the available heavy lists. If the maximum routable mass under capacity $f$ falls short by $L>0$, choose a subset of these triggers of mass $b$ whose lists after avoiding the pair have union of mass $l$, with $b-fl=L$. Such a subset exists by the flow criterion. Every maximum flow retains exactly $b-L$ on the subset and misses nothing off it. All of this retained mass goes into that union.

Write $\pi=t$ for the sampling multiplier in Section 6 of [joint accounting](joint.md) before the individual heavy factors $q_j$ are applied. The members of the subset each see mass at least
$$
 n=1-d-2(\xi_i+\sigma)-l
     \ge J_i+(x'-d)+(m+\rho)/2-l
$$
in $C_i$ outside the union, since (11) fails. Use zero in place of $n$ if it is negative. Each such edge has been weighted in the sampling upper estimate by $\pi f q_j$ after division by $\pi$, for the heavy row $j$ containing its trigger.

In comparing the expected conflict count with that estimate, one may deduct $\pi q$ times
$$
              \left(fbn-(b-L)(m-b)\right)_+
$$
from the estimate, where $q$ is the lower bound on the heavy sampling factors. Indeed the only use of these edges can have an endpoint which is a retained trigger of the subset, and the other endpoint a replacement for a trigger off the subset at the same light index. All flows from the subset stay inside the union. For each retained trigger the total mass of outside replacements is bounded by $m-b$ even with their heavy factors inserted. More explicitly, for an edge from a trigger of retention weight $v$ in row $j$ to a point $x$ outside the union, the weight actually needed after extracting the common heavy product denominator is at most $\pi q_j v f'_x$, where $f'_x\le f$ counts incoming flow from outside the subset. The saving is at least $\pi q(f-v f'_x)$. Summing proves the claim. These sets of edges are disjoint over ordinary indices.

Substitution of $fl=b-L$, $fJ_i=m$ and $x'-d\ge-F'/G$ gives the lower bound
$$
        fbn-(b-L)(m-b)
          \ge mL+fb(m/2-F'/G).
$$
Also $L\le b$, and adjoining the subset to the light row gives
$$
 \begin{aligned}
 F'&\ge b(1-x'-(b+\rho)/2-2(\xi_i+\sigma)-l)\\
   &\ge L\,\big(J_b+w/2-(1+3\eta)d-e_*h'-m/2\big).
 \end{aligned}
$$
For the last inequality put $C'=1-x'-(m+\rho)/2-2(\xi_i+\sigma)$. It is at least $J_i$ by the original load bound. Thus $b(C'-l)-LC'=(fC'-b)l\ge0$, and one can use any lower bound for $C'$ in $F'\ge LC'$. Substitute $x'\le Pd-h'/\lambda$ and $\xi_i=R+\eta d+\chi h'$ to get the stated bound.

Put $C=J_b+w/2-(1+3\eta)a$ and $D=(1+3\eta)a/w-1/2$. Since $h'\le F'$, $d\le a(1-m/w)$ and $L\le m$, this yields
$$
                    F'(1+e_*m)\ge L(C+Dm).
$$
For $g'\ge0$ and $0\le j'\le G_0/2$ satisfying
$$
     g'\left(j'(1+e_*m)-C-Dm\right)\le m(1+e_*m)
                        \qquad(0\le m\le w),
$$
the saving divided by $\pi q$ is therefore at least $g'(j'L-F')$. Indeed when this last quantity is positive, $F'\le Gm/2$ and it suffices to use the term $mL$. At a removable index the asserted bound is nonpositive because $L\le cF'$. The same is true at zero loss. On summing, one may deduct
$$
               \pi q\, g'\left(j' L_{\rm tot}-(H-X_*)\right)_+
$$
where $L_{\rm tot}$ is the **actual** total lost mass. To use this with intervals one needs a lower endpoint for the lost mass in the saving and an upper endpoint in the list requirements. The scalar condition on $m$ is a quadratic on a closed interval.
