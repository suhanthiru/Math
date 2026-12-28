# Three additions with one agent ranking the additions consistently

An allocation passes EFX₀ if each person values their own bundle at least as much as any other bundle after removing any single good from that other bundle, including a good they value at zero.

## Statement

Start with an EFX₀ allocation of finitely many old goods among any positive number of agents. All valuations on the enlarged inventory are monotone. There are three new goods. Designate one agent $p$. Assume the following conditions.

* Each other agent weakly prefers substituting any old good for any one of the additions in any common context.
* There is a weak ranking of the three additions by $p$ such that, for every **old bundle** $C$, $x$ ranked at least as high as $z$ implies $p(C+x)\ge p(C+z)$. One may choose a consistent tie breaking. No comparisons of two additions on different bundles or rankings of pairs of additions are assumed.

**Theorem.** There exists a complete EFX₀ allocation with all old bundles intact up to permutation. Each agent weakly improves and $p$ covers every other augmented bundle in full. With a given ranking for $p$, at most two placements of the three additions suffice, chosen without seeing her other preferences.

In particular the theorem applies to any number of nonnegative additive agents with the three additions weakly below the old goods in all rows except one.

## Matching formulation

Use $k+1$ labeled tokens for the old bundles, including empty bundles, and $k$ known agents, the agents other than $p$. The case $k=0$ is immediate. A known row may have arbitrary scores on the tokens, monotone in the set of additions attached to each token. Each row has a fixed utility floor $f_i$. Initially some matching of the rows to distinct tokens meets all floors.

A placement of some or all additions specifies one slot per token. A row accepts a slot if it meets her floor and covers every deletion of an **addition** from any slot. A matching uses only accepted slots. The remaining free slot is said to be available, or withheld. Availability means some such matching exists. An agent *wants* a slot if she strictly prefers it to her current assignment. Switching to a wanted free slot preserves feasibility and raises one utility. A Pareto maximum over matchings with a fixed placement thus pays each row at least her price of its free slot.

We prove the following stronger conclusion about one or two complete placements.

1. For each initially available token, its possibly enlarged slot is available in at least one placement.
2. Every augmented slot in either placement is available in some placement, or is weakly dominated at $p$ by an available slot on the same token, by the stated ranking.

For the physical problem use the original utilities as floors. The old slot of $p$ is available initially. Let $p$ choose a favorite among the available slots in the resulting placements, and use the corresponding matching. This proves her floor and the full comparisons. Bare old slots pass all physical deletion tests by the old EFX₀ inequalities and the floors. In any augmented slot deleting an old good leaves at most the price after deleting an addition for each known observer, by substitution. It suffices more generally that any old deletion be covered by the larger of that observer's floor and the greatest deletion price obtained by removing an addition from the slot.

## Two matching facts

**Availability under an enlargement.** Enlarge one slot. If the enlarged slot can be withheld, every previous availability survives at the same label. For clarity, take a matching leaving the enlargement free and compare with an old matching leaving another slot free. Their alternating path runs from the enlarged label to that old free slot. Give the enlargement to the last row on the path whose old assignment is now unacceptable, or to the first row if none. This is acceptable by monotonicity for the first row, and for any row losing her old assignment the enlargement itself beats that assignment by a new deletion. Use the new matching before that row and off the path, and the old matching after it.

**Availability across placements.** Use either of the following hypotheses.

* In one placement every augmented label is available.
* In two placements exactly the same labels are augmented and each receives one addition. A common matching by labels works in both. Every augmented label is available in at least one placement.

Then every initially available label is available somewhere in the family.

In a single placement any row accepting an available slot has her label in the common matching available too. Indeed compare that matching with one freeing the accepted slot. Switching along the alternating path to the accepted slot shows every label on the path is available. If the row's label is off the path, use the path alone to free the accepted slot while preserving the row's assignment, then switch that row to it. In the one-placement case any fixed matching can serve as the common matching.

Let $D$ be the labels unavailable throughout the family. These are all unchanged, matched to exactly $|D|$ rows in the common matching. No such row accepts a label outside $D$ in a placement in which that label is available. Her threshold therefore cannot be higher than her original floor. Indeed, if a most expensive deletion beats the floor, its parent slot is acceptable. In the first case that slot is available. In the second case the deletion demands are identical bare prices in both placements, so the same parent label is acceptable in the placement where it is available. Both give a contradiction.

Consequently each of the $|D|$ rows originally accepted only labels in $D$, since an acceptable bare token stays acceptable when enlarged at an unchanged threshold. Every initial matching must use all of $D$, proving the claim.

## The first addition

Fix a Pareto-maximal initial matching, with free token $A$ and utilities $u^0$. Everyone covers $A$.

If nobody wants any single addition on $A$, first check whether anybody wants a pair there. If nobody does, put all three on $A$. It stays free and the one-slot lemma finishes. Otherwise put a wanted pair on $A$, which still permits withholding it, and switch a wanting agent to it. Pareto improve to exhaustion with this placement. The free slot is bare, since otherwise all payments would be bare with a strict Pareto improvement on the initial matching. Put the last good there. This preserves the two enlarged choices and all initial ones by two uses of the one-slot lemma.

In the remaining case take $x$ highest in the given ranking among those single additions wanted on $A$ by at least one known agent at $u^0$. Put $x$ on $A$ and switch such an agent to it. Extend to a Pareto-maximal matching at this placement, with payments $u\ge u^0$ and at least one strict gain. Again its free token $B$ is bare. In particular all payments cover
$$
                          t_i=\max\{f_i,i(A),i(B)\}.
$$

## The rows available to take one of two tokens

Keep $A,B$ aside. In the graph from rows to the other $k-1$ bare tokens, use the threshold $t_i$. There is a matching covering those tokens by the matching at $u$. Let $P$ be the rows which can be left unmatched in such a matching, and let $H$ be all their neighboring tokens.

We use $|H|=|P|-1$. Indeed start from one unmatched row and follow edges to tokens and matched edges back to rows. The reached rows are exactly $P$, by switching along paths and by comparing any two such matchings. All reached tokens are matched to reached rows and every reached row except the starting one has a reached matched token. In any matching covering these $k-1$ tokens, $P$ thus fills $H$ except that one row of $P$ is free. The remaining rows, denoted $Q'$, fill the remaining bare tokens. Matchings on these two groups may be chosen independently.

At least one row of $P$ accepts **bare $B$** at $t_i$. Otherwise each row of $P$ has $t_i>i(B)$, so her $t_i$ equals $\max\{f_i,i(A)\}$. The initial matching with $A$ free pays at least this much. Those $|P|$ rows could then use only the $|P|-1$ tokens of $H$, an impossibility.

Call an addition $a$ eligible if $A+a$ is accepted at $t_i$ by some row of $P$. The set $D_0$ of eligible additions contains $x$ by the matching at $u$. For any distinct $a,b$ with $a$ eligible, both $A+a$ and $B+b$ can be withheld in the placement with just those additions. Indeed the deletion thresholds are exactly $t_i$, and either special slot can be given to a suitable row of $P$ while filling all other bare tokens. The same argument needs only one acceptable special slot if it is the other one that is to be withheld.

## A maximum with one addition in use

Consider all matchings paying at least $u$ of either form below, using just one addition.

* Hold $A+a$ with $a\in D_0$, leaving $B$ free.
* Hold $B+b$, leaving $A$ free, with at least one **unused** addition in $D_0$.

The matching at $u$ belongs to the first class. Choose a Pareto maximum over their union, with utilities $v$. All rows cover both bare $A,B$.

If nobody wants either unused addition on the free token, put both there. To check availability, first put one of them there, choosing an eligible one when this token is $A$. Both changed slots are then available by the preceding graph calculation, so all initial choices survive. The second addition leaves this same slot available by the matching at $v$, since every deletion is covered. The one-slot lemma finishes.

Otherwise pick a wanted unused addition at the free token. Suppose first that the new singly augmented slot is acceptable at $t_i$ to some row of $P$. This always holds at $B$, and at $A$ it means the chosen addition is eligible. Put it there. Both augmented slots are now available and the matching at $v$ still works.

Switch a wanting agent to that slot, then improve to a Pareto maximum at this two-addition placement. **The final free slot must be bare.** Otherwise drop the addition on the free slot. The resulting matching still pays at least $u$ and strictly improves $v$. If $A$ remains augmented its addition was eligible, while if $B$ remains augmented the just released addition at $A$ was eligible. This contradicts maximality over the two classes. On the bare free token put the third addition, which is covered after deletion. The one-slot lemma preserves all choices.

## The exceptional switch and the two placements

The remaining possibility is that $A$ is free, and $A+z$ is wanted at $v$ for an ineligible $z$. Let $y$ be the addition distinct from $x,z$, regardless of which good is currently on $B$. The wanting agent $q$ lies in $Q'$ and also wanted $A+z$ at $u$ and $u^0$. In particular $x$ ranks at least as high as $z$.

Return to the matching at **$u$**. Among the agents of $Q'$ draw arrows to holders of strictly preferred tokens in $Q'$. There is no cycle, since rotating one would improve $u$. Choose a source with a directed path to $q$, possibly of length zero. Call its bare token $C$. Every row in $Q'$ covers $C$ at $u$. Every row in $P$ prices $C$ below $t_i$, since $C$ is outside $H$.

Use these two placements, leaving other tokens unchanged.
$$
\begin{array}{c|ccc|c}
 & A&B&C&\text{available labels}\\ \hline
 1&A+x&B+y&C+z&A,B\\
 2&A+z&B+y&C+x&A,C
\end{array}
$$
For a common matching withholding $A$, match $P$ to $H$ and $B+y$ as above. Use the assignments at $u$ for $Q'$, with $C$ enlarged. These payments cover all three bare prices and the floors. To withhold $B$ in the first placement use $A+x$ for $P$ instead. To withhold $C$ in the second, retain $B+y$ for $P$ and shift the selected path in $Q'$. Each row before $q$ receives the next bare token and $q$ gets $A+z$. All path rows strictly improve over $u$, so their comparisons still hold.

The two placements have the same thresholds, with a common matching by labels. Every changed token is available in at least one. Thus all originally available labels survive in the union by the second matching fact. The only augmented slot not explicitly offered is $C+z$ in the first placement, and $p(C+x)\ge p(C+z)$ with $C+x$ available in the second. This proves both conclusions. $\square$

## Finite checks

Run [the matching checks](third_control.py) with `python -I -S -B third_control.py`. The replay covers 6,439 test profiles, including 65 that use two placements. The general conclusion relies on the matching proof above.
