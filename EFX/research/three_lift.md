# Retaining old bundles under arbitrarily many additions

Research draft · 27 December 2026

EFX₀ requires each agent to value their own bundle at least as much as any other bundle after deleting any one good, including a zero-valued good. Write $\rho_i(S)$ for the largest remaining value to agent $i$ after one deletion, with value zero for the empty set.

**Theorem 1.** Start with an EFX₀ allocation among three nonnegative additive agents. Add any finite set of goods, each valued weakly below every old good by each agent. A complete EFX₀ allocation exists in which the old bundles are kept intact up to permutation, each agent gets one old bundle, and each weakly improves. Ties, zero values and empty old bundles are allowed. No common order among the additions is needed.

The main step is a consequence of [Yaqiao Li, Lemma 4, equations (6) and (7)](https://arxiv.org/pdf/2612.36871v1#page=7). It uses the structure of partial assignments on three agents. Neither the ten-good enumeration nor a limit on the number of additions enters the proof.

## The abstract result

Label three tokens $a_1,a_2,a_3$ with arbitrary nonnegative values to each row. Let $D$ be any finite set of other goods, called additions. Values $v_i$ are additive. Write $f_i=v_i(a_i)$. We claim there is a partition $Y_1,Y_2,Y_3$ of all tokens and additions, with exactly one token per bundle, such that

$$
 v_i(Y_i)\ge f_i,\qquad
 v_i(Y_i)\ge v_i(Y_j-d) \quad(i\ne j,\ d\in Y_j\cap D). \tag{1}
$$

There is no comparison with bare tokens in the second inequality.

**Proof.** First add a constant $M$ to the value of each token in every row, with $M$ greater than the total value of all additions in any row. Thus each token beats every set without a token. We can work with generic positive values preserving this strict separation. For general values take a sequence of generic perturbations converging to the inflated instance. There are finitely many assignments, so a constant subsequence passes the weak inequalities to the limit. This argument includes tied and zero original entries.

Use the inflated, generic values throughout the next steps, writing $i(X)$ for a row's value. Consider all partial EFX₀ assignments in which agent $i$ receives at least $i(a_i)$. This is nonempty since each can take her singleton token alone. Choose an assignment maximizing the sum of utilities within this set. It is Pareto maximal among **all partial EFX₀ assignments** since any improvement would preserve the three floors. Each agent holds at least one token by the strict separation, so each holds exactly one.

If complete, this already suffices. Otherwise apply Li's Lemma 4 to these three rows. The holdings are $E,N,T$ for the envier $e$, bystander $n$ and envied agent $t$, respectively, with one spare $g$. The spare is an addition. In Li's notation $K=U+g$ with $U\subset E$ and $n(K)>n(N)$. Since $N$ contains a token, $K$ must contain a token. It must be the one in $E$. Thus $K,N$ contain exactly the two tokens outside $T$.

**Choose an endpoint $j\in\{e,t\}$ whose original token $a_j$ is outside $T$.** Such an endpoint always exists since the two original tokens are distinct. Denote the other endpoint by $k$. For this choice of $j$, equations (6)–(7) of Li's lemma give a partition $Y,Z$ of $E\cup N\cup\{g\}$. Giving $T$ to $k$, $Y$ to $n$ and $Z$ to $j$ is complete EFX₀. Specifically, the lemma gives $n(Y)\ge n(N)$ and $n(Y)\ge\rho_n(Z)$, where $\rho_i$ is the maximum value after one deletion. The bystander already covered $T$. The other endpoint keeps $T$ or receives the bundle she envied and covers deletions of both $Y,Z$ at her old utility. Finally $j(Z)> \max(j(Y),\rho_j(T))$.

The only floor that could be lost is $j$'s. Equation (7) gives

$$
 j(Z)\ \ge\ \max\{j(K),j(N)\}\ \ge\ j(a_j).
$$

The last inequality uses the chosen location of $a_j$. All three floors hold, so all three bundles again have one token each. The complete assignment need not dominate the intermediate maximizer. We require only the original floors.

After taking the stated limit, subtract the inflation $M$. It cancels on both sides of each comparison in (1), because deleting an addition leaves the token in place. This proves (1). $\square$

For one or two agents, pad to three with dummy agents and one token each. Every dummy values her own token at 1 and everything else at zero. Each genuine row values every dummy token above her total value of all genuine tokens and additions. The floors force each dummy to retain her token. No dummy can receive an addition, because deleting it would expose the dummy token to a genuine observer in (1). Thus the conclusion also holds for one or two agents.

## Returning to physical deletions

Replace token $a_j$ by its original bundle $B_j$ of physical goods. An unaugmented bundle passes all deletion tests by the old EFX₀ inequalities and the floors. In an augmented bundle deleting an old good loses at least as much value as deleting an addition. This proves Theorem 1.

The following weaker condition also suffices. For every observer $i$ and every nonempty old bundle $B$, let $b$ be a least valuable member of $B$ in that row. Write $H=\{d\in D:v_i(d)>v_i(b)\}$. Require

$$
 H=\varnothing\quad\text{or}\quad v_i(B-b)+v_i(H)\le f_i . \tag{2}
$$

If some attached addition is no dearer than $b$, use (1). Otherwise all attached additions belong to $H$, so the floor covers every old-good deletion. For an observer's own original bundle, the floor also covers deletions from that bare bundle even if ownership changes.

## An unrestricted-size test for four agents

**Theorem 2.** Let there be any number of agents with an old EFX₀ allocation. Choose a nonempty group $C$ of at most three agents. Suppose (2) holds for the observers and old bundles in $C$, using the actual old utilities as floors. For every observer $i\notin C$ require

$$
 v_i(B_i)\ \ge\ \rho_i(B_j\cup D)\qquad(j\in C). \tag{3}
$$

Then one can allocate all additions among $C$ by permuting only its old bundles, preserving all utilities as lower bounds and complete EFX₀. Indeed Theorem 1 and its local version handle the comparisons within $C$. Unchanged outside targets remain affordable, and by monotonicity (3) covers every deletion of every possible enlarged target. The same conclusion holds when the outside agents have arbitrary monotone valuations, provided the old allocation and (3) still pass for them.

In particular, with four additive rows satisfying (2) on all old bundles, draw $i\to j$, $i\ne j$, when $v_i(B_i)<\rho_i(B_j\cup D)$. **If the graph is not strongly connected, all additions can be allocated.** Take a strongly connected component with no incoming edge. It has at most three members. One may first permute the old bundles in any way preserving the original utility floors and test the new graph. For example, rotating an old envy cycle preserves all old deletion tests and raises the utilities of the participants.

When the additions are weakly below the old goods, $\rho_i(B_j\cup D)=v_i(B_j)+\rho_i(D)$ for nonempty $D$. Thus a necessary condition for failure of this lift is that every nonempty proper group has an incoming edge even after any allowed permutation. This need not hold just because the additions are numerous.

The strongly connected case remains. If every old token is valued equally in each row and every old good dominates the additions, (1) for four rows would already require EFX₀ on the additions themselves. This explains why the three-agent step does not by itself settle four-agent existence.

## Reproduction and example

The [group constructor](lift_group.py) first checks the old allocation. It tests (2) and (3) for every candidate group of size at most three until it finds one. A singleton accepting all the additions needs only (3). A missing group says nothing about feasibility beyond the test. Supply a JSON object with fields "values" and "old" on standard input, using zero-based bundles. Run `python research/lift_group.py` for the group test, adding `--solve` to enumerate at most $r! r^{|D|}$ assignments for a selected group of size $r$. The exhaustive phase rechecks all physical deletions.

For example the [test file](test_group.py) starts with one good per row and adds five goods, with three different favorite additions among the active rows. The first three rows all have edges to each other, as well as to the fourth. No edge leaves the fourth. Giving additions 4 and 5 to row 0, 7 and 8 to row 1 and 6 to row 2 raises utilities from (21,19,20,80) to (30,27,25,80). Run [test_group.py](test_group.py) to reproduce the 296 seeded checks and additional controls.
