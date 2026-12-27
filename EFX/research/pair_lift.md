# Adding a pair of goods with one unrestricted agent

Research draft · 27 December 2026

**Theorem.** Start from an EFX₀ allocation of a finite set of old goods to any positive number of agents with nonnegative additive valuations. Let $x,z$ be two further goods. Outside one designated agent $p$, every agent values each of $x,z$ at most as highly as every old good. Then there is an EFX₀ allocation including both additions in which every agent weakly improves. The old bundles remain intact, up to permutation. The two goods need not have a common order. The conclusion holds for one addition as well.

An old bundle can be empty. EFX₀ tests all physical deletions, including goods of zero value to an observer. We write $i(D)$ for the value of a set to $i$ and $D+x$ for adjoining a good. The exceptional agent may change between applications.

## Paths and the first addition

Draw a directed edge $i\to j$ when $i$ strictly prefers the current bundle of $j$ to her own. A source is a vertex with no incoming edge. Rotating a directed cycle strictly improves its members and keeps the multiset of comparison bundles unchanged. Thus it preserves EFX₀. Repeat to acyclicity, which takes finitely many rotations. In an acyclic finite graph every vertex is reachable from a source. We allow paths of length zero.

Let $u_i$ be the current utilities. Suppose a source $a$ with bundle $A$ can reach $p$, and all ordinary agents $i\ne p$ value an added good $y$ no higher than each good in $A$. For them every deletion of $A+y$ leaves at most $i(A)\le u_i$. If $p(A+y)\le u_p$, just give $y$ to $a$. Otherwise shift along a path from $a$ to $p$. Each vertex before the end takes the next old bundle, and $p$ takes $A+y$. The new utilities weakly dominate the old ones and all EFX₀ tests pass. This argument needs the size comparison only on the source bundle.

Name the additions so that $p(x)\ge p(z)$. Apply the preceding step for $x$, then rotate cycles again. Denote the resulting allocation by $X$ and its utilities by $u_i$. Exactly one bundle, say $X_r=A+x$, has an addition. If any other source reaches $p$, apply the same step there for $z$. Henceforth $r$ is a source reaching $p$. In particular

$$
 i(A+x)\le u_i\quad\text{for every }i,\qquad p(A+z)\le p(A+x)\le u_p .
$$

## The second addition

For any ordinary agent, the largest value after deleting one good from $A+x+z$ is the larger of $i(A+x)$ and $i(A+z)$. This follows from the size comparisons and also holds when $A$ is empty.

If no ordinary agent strictly prefers $A+z$ to her own bundle, every ordinary deletion test on the double addition passes at the current utilities. As in the first step, either leave $A+x+z$ at $r$, or shift a path from $r$ to $p$ if $p$ prefers it. This finishes the construction.

Otherwise choose an ordinary agent $i$ with $i(A+z)>u_i$.

**Case 1. There is a path from $r$ to $i$.** Shift this path, giving $A+z$ to $i$ and releasing $x$. This strictly improves each participant, even for a zero-length path. Ordinary agents tolerate every deletion of $A+z$ since they valued $A+x$ at most at their former utilities and $A$ dominates $z$ item by item. Agent $p$ tolerates the whole bundle. The unchanged comparison bundles still pass. Rotate any cycles.

If an unaugmented source reaches $p$, apply the first step there for $x$. Otherwise the holder of $A+z$ is now a source reaching $p$. Every agent now values $A+z$ at most at her current utility. The same holds for $A+x$ since utilities have only risen. Thus all ordinary deletion tests on $A+x+z$ pass, and the path to $p$ finishes the construction as before.

**Case 2. No path from $r$ reaches $i$.** Take a path from some source $b$ to $i$ and a path from $r$ to $p$. They are disjoint, since an intersection would give a path from $r$ to $i$. Write $B=X_b$, an unaugmented bundle.

If $p(B+x)\le u_p$, assign $z$ directly to $b$. Agent $p$ tolerates all of $B+z$, and every ordinary deletion test follows from $b$ being a source. Otherwise shift both paths, giving $A+z$ to $i$ and $B+x$ to $p$. Both terminal agents strictly improve. Every ordinary agent tolerates the deletions of the two new bundles by the source inequalities for $A+x$ and $B$. Agent $p$ tolerates $A+z$ in full. This assigns all goods and completes the proof. $$\square$$

## Applications and limits

* A sequence of one- or two-good blocks can be appended whenever, at each step, all but at most one agent rank that block below all earlier goods, allowing ties. Choosing the unrestricted agent and the internal order of a pair is local to that step. There is no bound on the length of the sequence.

The unrestricted four-agent question remains open here. No priority claim is made.
