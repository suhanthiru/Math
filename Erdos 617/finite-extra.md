# Extra finite tests using the other colors and the locations of missing pairs

**Research draft, 16 December 2026.** This supplements the [finite count](finite-counts.md). Use the same notation. In particular $r$ is the number of colors, $w=r-1$, $B(t)=\binom t2$, and $W_*$ is a lower bound on the number of missing pairs in each $r$-set in the selected color $G$. The private cliques $C_i$ have sizes $w-d_i$, with minimum degree excess $v_i$. A light pivot has $d_i=0$. Each visitor meets at least two pivots, its supports, and is assigned to one of them where it misses the fewest private members. The assignments at $i$ have count $c_i$, total support surplus $h_i$ and $z_i$ marked doubles, where a mark signifies a light partner. Write $S_i=f_i-c_i$ for the number of visitors meeting $i$ but assigned elsewhere. Denote the total number of visitors by $m$ and their total support surplus by $H$.

Start with [the clique degree bound](clique-degrees.md) for $k\ge4$. All edges of the induced graph still have their original colors. Apply (3) of that note to limit each pivot excess $v_i$. Use the least of the resulting edge budgets to limit the total costs after the pivot excesses have been selected.

## Incidences of all assignments

For each $i\ne j$ let $a_{ij}$ count assignments at $i$ that also meet $j$, including visitors with more than two supports. The row and column sums of this matrix are $c_i+h_i$ and $S_j$ respectively. Each entry is at most
$$
                  \min(2a+v_i+v_j-\gamma,S_j,c_i).
$$
If $j$ is nonlight take also $a_{ij}\le c_i-z_i$. If $j$ is light use $a_{ij}\le z_i+h_i$ since every unmarked visitor using a light partner has at least three supports. If $W_*\ge6$ and both $i,j$ are light, use $a_{ij}\le h_i-c_i$. Indeed all assignments at $i$ have support size at least three, and those of size three at that row use two nonlight partners by the three-list test. Thus the nonlight columns at that row must also take at least $2(2c_i-h_i)_+$ incidences.

Check that the upper bounds suffice for all column and row sums. In each row the light columns must take at least $z_i$ and the nonlight columns at least $c_i-z_i-h_i$. If $\gamma\ge2a$, the columns with $v_j=0$ together can take at most $c_i$ in a row since no visitor has two zero-excess pivots. With this extra upper bound still require each row to have sufficient capacity, and all rows together to have capacity for the total demand of these columns.

## Ordinary double groups with opposite assignments

Use the tests from [the opposite-direction argument](oriented.md) with the averaging from [the 23- and 24-color argument](twenty-four.md). We record details to specify the enumeration.

Take distinct nonlight $i,j$. For doubles assigned at $i$ with partner $j$ write $n$ for their count, $d=d_i,\ b=d_j$ and $n'$ for a lower bound on how many go in reverse. With
$$
  N_{ij}=(f_i+f_j-m-H)_+,\qquad U_{ij}=\min(d_i+d_j,2a+v_i+v_j-\gamma)
$$
take $n\le\min(S_j,c_i-z_i-{\bf1}_{h_i>0},U_{ij})$. The reverse count is at most $M=\min(S_i,c_j-z_j-{\bf1}_{h_j>0})$ and at least
$$
             m_0=\left(c_j-z_j-h_j-
                \sum_{p\ne i,j,\ d_p>0}\min(S_p,U_{jp})\right)_+ .
$$
Thus require $n\ge N_{ij}-M,\ m_0\le M$ and use $n'=\max(m_0,N_{ij}-n)$. The $m_0$ values for fixed $i$ must sum to at most $S_i$.

Select any $u\le\min(n,3)$ forward doubles and $n'$ reverse ones. Bound $P+Z$ on this forward subset, where $P$ is the sum of misses in $C_i$ and $Z$ its number of internal missing pairs. For each cut size $g$ between the private cliques and each sorted list of the $u$ forward miss counts $p$, use the largest possible opposite misses $q^*$ in Section 1 of [the finite count](finite-counts.md). For $z=0,\ldots,\lfloor u^2/4\rfloor$ internal missing pairs use the $z$th smallest loss
$$
                       (q_1^*+q_2^*-(w-b-1))_+
$$
among forward pairs, with cost zero for $z=0$. This underestimates how much the total opposite misses must fall from their maxima, since the largest loss on the actual missing pairs is at least this large.

For each reverse double let $y$ count misses in $C_j$, $t$ in $C_i$. Its loss $w-y-t$ less the possible missing pairs with the forward subset is at least
$$
 c_0=\min_t\left(w-t-\min(t,w-b-1,w-t,\lfloor g/t\rfloor)
                         -|\{p:p+t<w-d\}|\right)
$$
using multiplicities of $p$, with $0\le t<w-d$ and the quotient omitted at zero. For a missing pair of reverse doubles the sum of those adjusted losses is at least $c_2=\max(2c_0,w+d+1-2\lfloor\sqrt g\rfloor-2u)$, where the square root can be capped also by both private sizes minus one. Thus use the least of
$$
               (n'-2a')c_0+a'c_2-a'(n'-a')
               \qquad (0\le2a'\le n')
$$
for the total reverse loss after all its missing pairs are deducted, by the triangle-free matching estimate. Apply (2) in the finite count to this union of doubles using the indicated costs. Let $A_u$ be the largest value $P+z$ passing. This gives for the full group, writing $P_n,Z_n$ for the corresponding counts,
$$
 \frac unP_n+\frac{u(u-1)}{n(n-1)}Z_n\le A_u
$$
by averaging over $u$-subsets, when $n\ge2$. Use $Z_n\le\lfloor n^2/4\rfloor$ to bound $P_n+Z_n$, and use $P_n\le n A_u/u$ separately. At $n=1$ use $A_1$ directly. Take these together with the single-direction group bounds.

Add groups for each row, keeping maximum misses and maximum misses plus internal missing pairs as in [the matching note](stars.md). For the $h_i$ units of surplus, enumerate the support sizes again and bound the individual misses by the three-list, four-list and union estimates. As before allow every pair from different groups to be missing. Apply the joint limit on all the light-marked groups at $W_*\ge8$. Reduce the miss ceiling at each row when the new bound allows it.

There is one further restriction. Suppose $W_*\ge6$. Let
$$
         A=2H+Z-F_L-\sum_{i\ {\rm light}}(2c_i-h_i)_+
$$
where now $Z$ is the total marks and $F_L$ the total light incidences. This is an upper bound on the loss of light incidences from two per surplus unit at nonlight rows. For an assignment there with surplus $p\ge2$ the saving is at least $p-1$, since it uses at most $p+1$ light partners. Deduct these savings for the given row from $A$. Among triples at that row, at most the remaining amount can have fewer than two light partners. For the others use the three-list test with both partner deficits zero.

## Deleting only centers of a known type

Use $w\ge23$, $W_*\ge5$ and suppose no light row has an assignment. Fix an exceptional nonlight index $e$. The test uses
$$
            Y=C_e\cup\{\text{the }z_e\text{ marked doubles}\}
                 \cup\{\text{any }N=(c_e-z_e-h_e)_+\text{ ordinary doubles at }e\}.
$$
For the number in each partner group use the upper bound
$$
 g_i=\min(S_i,U_{ei},z_e\text{ if }i\text{ is light, otherwise }N).
$$
Ignore groups with cap zero. At the nonlight partners require $u_i=d_i+1-c_i\in\{0,1\}$. Take $Q_i$ from Section 4 of [the finite count](finite-counts.md), using the reduced miss ceiling, and require $Q_i\ge1$. If these preconditions fail skip the test.

Use labels as in [the star argument](stars.md). Every missing pair has one or two affected partners. With one affected partner its list is empty. With two nonlight partners $i,j$, if $(Q_i+1)(Q_j+1)>w+d_i d_j$ give it a label with list size at most its threshold. Otherwise leave it without a label. With two light partners one can choose a light label with list of size at most three. With a light partner and a nonlight partner $i$, use $i$ if its list has size at most $Q_i$. Otherwise the light list has size at most three if $Q_i\ge2$, and at most five if $Q_i=1$. These follow from $ab\le a+2b+1$ where $a$ is the light list size. A light label using threshold five in the last case is called a wide label.

At each nonlight partner the matching bound permits no pair at $u_i=0$ and matching number at most one at $u_i=1$. Every pair with that label has at least one endpoint from its partner group. A graph of matching number at most one is empty, a star or a triangle. Thus either the label can be eliminated by deleting a single member of its partner group, or at most $\max(3,g_i)$ pairs use it. Indeed if a star has center outside the group, all its leaves are inside it. Try every subset of the $u_i=1$ labels as the ones paid for with a deletion. Labels use disjoint partner groups, so decrease each corresponding cap by one and decrease the ordinary total $N$ by the number of deletions. Skip impossible choices where the remaining caps sum to less than the remaining total. Do this test only if the remaining order $s$ of $Y$ is always at least $r$.

For each choice start an upper bound $M$ on the remaining missing pairs by counting the undeleted nonlight labels at their stated limits. For each nonlight $i$ take all preceding nonlight partners $j$ with which a pair can be unlabeled. Let $P$ sum their reduced caps. The number of unlabeled pairs from $i$ to such earlier groups is at most
$$
                    \max_{0\le u\le\min(g_i,N)} u\min(P,N-u)
$$
using the updated caps and ordinary total. Add these estimates to $M$.

All pairs bearing a given light label, including wide ones, share a center. Two disjoint pairs would have at least $2(w-5)>w+6$ contacts at the light clique, and a triangle at least $3(w-5)/2>w+3$. Both contradict the bound from the missing pairs on that clique together with these endpoints. Each wide pair at light label $i$ joins its group to a nonlight partner group with $Q_j=1$. Let $A$ be the sum of the updated caps for such nonlight groups, limited by $N$. If $A>0$ add $\max(g_i,A)$ for each retained light label, since choosing the center on one side leaves only the other side available for its leaves.

Let $n_*$ count the possible light labels. The remaining light pairs now use threshold at most three and can contribute at most
$$
                B(n_*)+n_*\left\lfloor\frac{W_*+M}{W_*-4}\right\rfloor .
$$
As before, use $2n_*$ at $W_*\ge8$ and $n_*$ at $W_*\ge10$ instead. Compare $M$ plus this last contribution with the necessary lower bound $\max(W_*,w(s-r))$. In addition, for every deleted center from group $i$ use the lower bound
$$
 w(s+1-r)-s+w-d_e-\min(1+\lfloor\sqrt{1+d_e d_i}\rfloor,w-d_e-1,w-d_i-1).
$$
Indeed restore just that center and count its known neighbors in $C_e$, which has been retained in full. A strict contradiction for every admissible subset of deletions excludes the trace.
