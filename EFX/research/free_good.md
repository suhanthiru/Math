# Prescribing both recipients while freeing a good

Three agents have nonnegative additive prices on a finite set $S$. Give each a minimum $l_i\ge0$. A **feasible pair** assigns disjoint subsets to two distinct agents, paying each at least her minimum and satisfying their mutual EFX₀ tests. A full pair partitions $S$. Write $\rho_i(B)$ for the maximum one-good deletion price at $i$, zero on the empty set.

**Exchange theorem.** Suppose at least one feasible pair exists. In every full feasible pair suppose the omitted agent $i$ sees a deletion of a nonempty payment worth **at least $l_i$**. Then for any prescribed two agents there is a feasible pair assigning them all but exactly one good. The identity of the unused good may depend on the two agents.

There is no inventory bound, strict-price hypothesis or genericity requirement. The proof uses no structural lemma for three agents.

## Completing two payments

Any partial mutually EFX₀ assignment to two agents can be completed on the same inventory weakly improving both. We give the proof to make the input explicit.

For positive prices take a Pareto maximum dominating the assignment. Suppose it leaves a spare $g$. At the current utility floors call a set safe if both agents cover its deletions. Every set desired strictly above floor by some agent contains a safe set desired by some agent, by shrinking minimally. For each payment $P_i$ choose such a subset $C_i$ in $P_i+g$. It cannot improve $i$, since otherwise the other payment could stay. Thus it improves the opposite row alone. If either chosen set omits $g$, exchanging the claims improves both. Otherwise write $C_i=R_i+g,\ L_i=P_i-R_i$. Then $i(L_i)\ge i(g)$. For the opposite row $j$,
$$
             i(L_i+R_j)\ge i(g+R_j)>i(P_i).
$$
Take a safe desired subset in each $L_i+R_j$. If such a subset improves $i$, give it to $i$ and $C_i$ to $j$. Otherwise exchange the two new subsets. Either construction contradicts Pareto maximality. This is the two-agent completion argument.

For weak prices, first fill an empty payment with a singleton spare while possible. If incomplete, both payments are now nonempty. Refine each row as in the single-witness proof, favoring the row's own goods before a binary perturbation. All original strict comparisons persist and the original payments remain mutually EFX₀. Apply the positive result. The completed payments cover every deletion and weakly improve the original utilities at the original prices as well.

## Proof of the exchange theorem

Prescribe recipients $i,j$ and call the third agent $k$. Suppose there is no feasible pair for $i,j$ leaving a good unused. By completion there is a full feasible pair. Some full feasible pair includes $k$. Otherwise $k$ can take a most expensive deletion of one of the two payments, retaining the other payment with its owner. The new recipient covers all deletions of the retained payment and the other owner faces a subset. Complete this new pair.

Among full feasible pairs including $k$, maximize first $k(K)$ and then $|K|$, where $K$ is her payment. Write $U=S-K$ for the other payment.

The omitted row can take a most expensive deletion. If that deletion came from $K$, then $i,j$ could be paid leaving a good unused. Thus $U$ is nonempty and the omitted row can take a best deletion of $U$, hence also $U$ intact with $k:K$ retained. Now reverse the two rows' roles. We have proved the following simultaneous facts. For **each** $r\in\{i,j\}$, let $g_r$ be a cheapest good of $U$ at $r$, and let $A_r=U-g_r$. Then
$$
        r(A_r)\ge\max\{l_r,\rho_r(K)\},\qquad
        k(K)\ge\rho_k(U).
$$
The full pair $k:K+g_r,\ r:A_r$ would improve the maximized price or the cardinality tie break. Agent $k$ still covers every deletion of $A_r$. So the remaining test must fail:
$$
                   \rho_r(K+g_r)>r(A_r).                    \tag{1}
$$

If $r(K)>r(A_r)$ for either row, give her $K$ and the opposite row $s$ the set $A_s$. This works since $r(A_s)\le r(A_r)$, and leaves $g_s$ unused. We may therefore suppose $r(K)\le r(A_r)$ in both rows.

By (1) some **proper** subset $B$ of $K$ satisfies
$$
                      r(B+g_r)>r(A_r).
$$
Choose $B$ of minimum cardinality, allowing **either** row $r$ to qualify. Let $s$ be the opposite row. Assign
$$
                     r:B+g_s,\qquad s:A_s .
$$
By the cheapest-good order at $r$,
$$
            r(B+g_s)\ \ge\ r(B+g_r)>r(A_r)\ge r(A_s).
$$
Thus $r$ reaches her minimum and covers even the full opposite payment. Row $s$ reaches her minimum. Removing $g_s$ from the first payment leaves $B\subseteq K$, worth at most $s(A_s)$. Removing any $x\in B$ leaves $(B-x)+g_s$, worth at most $s(A_s)$ by minimality with row $s$ as candidate. This is feasible, and $K-B$ is nonempty, a contradiction.

Finally fix one unused good and complete on the inventory without it. This proves the theorem. $\square$

The deletion hypothesis can be weakened for a prescribed pair. It is enough to have a full feasible pair containing $k$ and the deletion hypothesis on full pairs containing $k$. Only the first step of the proof ever uses a full pair omitting $k$.

## Exact controls

The [weak-price checker](free_good_check.py) enumerates all binary profiles on one to four goods up to row permutations, and each minimum from zero through the number of goods. It also samples 14,400 integer profiles with four to eight goods. It directly checks all full assignments and all assignments omitting exactly one good, allowing empty payments. The [output](../evidence/free_good_check.txt) gives 5,366 binary and 7,928 sampled instances meeting the global hypotheses, and 54,995 checks of the local hypotheses for given recipients.

The [fixed-point checker](partial_owners.py) uses 6,000 generic price profiles, checking all six orders of the three raises in each round. In all 2,491 qualifying instances every prescribed pair obtains a split at the terminal levels missing exactly one good. The [log](../evidence/partial_owners.txt) includes 89,694 intermediate checks. These are controls for the abstract payment argument. They assume no actual incomplete offers.

~~~text
python -I -S -B research/free_good_check.py
python -I -S -B research/partial_owners.py
~~~
