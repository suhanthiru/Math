# Expanding uniform cycles of length seven and nine

A **uniform rim** of length $n$ is an induced cycle with $x_e=1-1/n$ on its edges. Every contact then has exterior mass $2/n$. We allow that mass to be split among several labels, including links to other rims. The question concerns preserving the *joint distribution* of the odd exterior links.

## Sufficient conditions for degree-two contractions

Contract any number of pairwise disjoint uniform rims of a feasible subtour point, retaining exterior labels. Suppose a distribution of connected spanning even multigraphs on the contraction satisfies the following conditions.

* In every outcome the degree at each contracted rim is two. The two incidences may even use the same contact or the same label.
* Every exterior link incident to a contracted rim has mean $x_e$. The remaining links have means at most $4x_e/3$.

**Theorem.** If every rim has length in
$$
 \{7,9\},
$$
there is a four-thirds cover after simultaneous expansion. It retains each exterior count or adds two to it. All original counts on links away from the contracted rims remain unchanged. A four-thirds cover means a distribution of connected spanning even multigraphs with expected edge counts at most $4x_e/3$ for every edge.

## An allocation lemma for any length

Write the two contacts of an outcome at one rim as an unordered pair, allowing repetition. A **local plan** conditional on this pair chooses an arc $I$ with the pair as endpoints. On a repeated contact take the empty arc. Optionally it specifies an interior contact $j$ of $I$ to request a doubled exterior link. If $j$ is specified, split $I$ there into two nonempty portions. Otherwise there is just $I$. Let $\mathcal J$ denote the nonempty portions. Require
$$
 \Pr(\text{request}\mid\text{pair})\le1/4,\qquad
 \Pr(\text{request at }j)\le 1/(6n)\quad\text{for every }j. \tag{1}
$$
For every subset $F$ of the rim edges require
$$
 \mathbb E\sum_{J\in\mathcal J}
 \bigl(|F\cap J|-2\mathbf1_{F\cap J\ne\varnothing}\bigr)
 \le \frac{n-4}{3n}|F|. \tag{2}
$$
If such plans exist separately at all rims, the conclusion of the theorem holds.

**Coupling.** Conditional on the full original row, a requesting plan at $j$ routes its request randomly to a physical label $e$ incident at $j$, with probability $x_e/(2/n)$. A label requested in this way has zero original count since the two original contacts are the arc endpoints. Give each contracted rim an independent fair role, sender or receiver. Allow a request only from a sender to a receiver, multiplying its conditional probability by four in that case. An uncontracted endpoint can be given a fresh fair role for this purpose. These choices at each sender are mutually exclusive and feasible by the first bound in (1), even when all possible destinations receive. Each individual request, with arc and label specified, has its intended probability after averaging roles. If no request is made, sample an arc from the conditional no-request plan. Thus the local marginal plans are realized simultaneously. A receiver may accept many requests.

At each request add two copies of its label. By the second bound in (1), each end of $e$ contributes at most $(1/(6n))x_e/(2/n)=x_e/12$ in probability, or $x_e/6$ in mean copies. This allows two requesting ends even for different rim sizes.

**Omissions.** Use the complement of $I$ once and double $I$ except for one omission in each nonempty portion $J$. The expected count before omissions is $1+\Pr(e\in I)$, so the positive demand for omissions is
$$
 d_e=\tfrac12\bigl(\Pr(e\in I)-(n-4)/(3n)\bigr)_+.
$$
The supply of a portion is its probability, assignable to any edge of that portion. Inequality (2) on the positive-demand part of any $F$ says the demand there is at most the supply of portions meeting it. By the bipartite flow cut criterion, all demands can be met. Use leftover supply arbitrarily within each portion. These assignments may be sampled separately given the plan. The resulting edge means are at most $4(1-1/n)/3$.

The parity changes along the arc agree with exactly its two endpoints for a distinct pair. The full original walk remains connected through the main component of every rim, containing both original incidences. In a split arc the one detached component contains $j$ and is joined by the new doubled link to a receiver, whose own rim stays connected, or to an uncontracted vertex. This proves the allocation lemma.

## Laws of pairs for seven and nine

Scale the pair law by $n$, so the weighted degree at every contact is two, counting loops twice. This polytope is the convex hull of the following **atoms** on the contacts.

* A vertex can carry a single loop.
* Two vertices can form a doubled edge.
* An odd cycle of length at least three can carry weight one on every link.

Take disjoint unions covering all contacts. To justify the assertion, a dependence of the unoriented incidence columns on the positive support would allow perturbation in both signs. Thus every component at an extreme point has at most as many edges as vertices. A leaf forces its only edge to have weight two, saturating both ends. Otherwise all degrees of the support are at least two, counting a loop twice, so the component is a cycle. An even cycle permits alternating perturbation. The remaining weights are forced as listed.

It suffices to plan for each atom. Mix the plans with the decomposition probabilities and condition on the original pair, keeping its original joint law with the rest of the graph. Both bounds in (1) and all the inequalities (2) survive. Write $w_I$ for the weight of a pair, indexed by its shorter clockwise arc $I$.

### Seven contacts

Start with shorter arcs without requests. In (2) multiplied by seven, only a length-three arc wholly contained in $F$ can give a positive summand. Its contribution is its weight, at most two. The right side is $|F|$. For at most four edges the number of such arcs is at most $\max(0,|F|-2)$. At five edges there are at most two unless the edges form one run. In one run the three possible arcs have six distinct endpoints. The bound can fail only if all three weights are two, since the atom weights are integral. The remaining vertex then has a loop. At six edges there are four possible arcs and the first and last share an endpoint, bounding the total by six. The full cycle works by total mass seven.

For the exception number the edges $i$ from $i$ to $i+1$ modulo seven so that the loop is at zero and the three arcs start at $1,2,3$. For one copy of the first pair take the longer arc, omitting edge four. For the other take the short arc, omitting edge two. For the two copies of the second pair omit edge three in each. For the two copies of the last pair omit edges four and five respectively. The loop uses the entire cycle once. Each edge now has expected count $8/7$. No exterior doubles were needed.

### Nine contacts

The following finite local lemma includes the full verification procedure. No bound is put on the size or support of the quotient. Number the rim edges $i$ from $i$ to $i+1$ modulo nine. Start with shorter arcs. For each contact $j$ put
$$
 M_j=\sum_{I:\ |I|=4,\ j\in\operatorname{int}I}w_I .
$$
On any four-edge arc request a split at each of its three interior contacts $j$ with individual probability $1/(6\max(3,M_j))$. These choices are disjoint and their sum is at most $1/6$. The unconditional request probability at $j$ is at most $1/54$. Do not request on other arcs.

For this plan define $g_F(J)=|J\cap F|-2\mathbf1_{J\cap F\ne\varnothing}$. Write $B_F(I)$ for the interior contacts of $I$ having a hit of $F$ on each side. The exact test (2), multiplied by $9\cdot180$, is
$$
 180\sum_I w_I g_F(I)
 -\sum_{I:\ |I|=4} w_I \sum_{j\in B_F(I)}
       \frac{60}{\max(3,M_j)}
 \le 300|F|. \tag{3}
$$
The subtraction counts the second portion meeting $F$. All entries are integers since $M_j\le6$.

The [standalone checker and table](check_odd_rims.py) verify the following finite lemma by integer arithmetic. Up to rotation and reflection **eight** atoms fail (3) for at least one $F$. For each of these eight atoms the table gives a replacement plan satisfying (1) and (2). Here is the enumeration and certificate format to reproduce the calculation.

1. At the least unused vertex choose a loop, a doubled edge, or a simple odd cycle on it and a subset of the other unused vertices. For a cycle retain just the orientation whose second vertex precedes its last. Recurse on the remaining vertices. This gives 79,892 atoms. A doubled edge appears twice in the resulting list of nine pairs.
2. Take every nine-bit vector up to cyclic shifts and reversal, giving 46 representatives. For each vector run (3) on **all** atoms. Every failure is recorded by the lexicographically least dihedral image of the sorted pairs, each given by shorter distance and clockwise start. The orbit of a failing atom is therefore found regardless of the relative orientation of the atom and the subset.
3. For each exceptional representative start again with six unsplit shorter arcs for each occurrence of a pair. The table replaces specified numbers of these by arcs with a given direction and optional split. Each copy has mass $1/54$. Check nonnegativity and a maximum of one split per contact in total and a quarter of each pair's copies split. For each of the 512 subsets, the sum of $g_F(J)$ over the resulting portions must be at most $10|F|$. Check all eight representatives, then transport their plans by symmetry.

This proves the local lemma by exhaustive finite calculation. The seven-contact calculation is also replayed in the script. The theorem follows from the allocation lemma. It still assumes a degree-two law with the prescribed means at the contracted vertices. Constructing such a law in an arbitrary quotient is not justified by subtour feasibility alone.
