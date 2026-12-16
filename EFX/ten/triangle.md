# The outside agent in a three-cycle

This note is a hand reduction for a recurring configuration. It is independent of the computer refutations. The proof files keep the full cases, so this lemma can be omitted from the ten-good proof.

Use the notation of the main note. There are four agents, one free good f, positive generic additive values, and a lexicographic maximum X among all partial EFX₀ allocations. There is no assumption on the total number of goods here. Let s hold a singleton, let a and b be sources and let p be the remaining agent. Assume the cycle

    s --claim at a--> a --claim at b--> b --old envy--> s.

The claims use the same f. At each source t, the safe parcel is Pₜ = Rₜ ∪ {f}, and the unconsumed part of Xₜ is Qₜ. The labels a,b name the sources in this order, independently of priority. Define dᵢ(Z) as the largest value to i of any deletion of Z, with dᵢ(∅) = 0. Write i for the last-priority agent **among s,a,b**.

## Necessary conditions

Set

* Mₛ = max(vₛ(Xₐ), vₛ(P_b)),
* Mₐ = max(vₐ(X_b), vₐ(Pₐ)),
* M_b = max(v_b(Xₐ), v_b(P_b)).

At least one of the following must hold.

1. The outside bundle alone forces a higher floor, with dᵢ(Xₚ) > Mᵢ.
2. The last agent i is a source. Writing j for the other source, i prefers Pᵢ to Xⱼ, p is an old source too, and every h ∈ Qᵢ satisfies

       vₚ(h) > vₚ(Xₚ) − vₚ(Xⱼ) + min {vₚ(z) : z ∈ Xⱼ}.

   In addition, either |Qᵢ| = 1 or p comes after i in the original priority.

Consequently an envied fourth bundle and dᵢ(Xₚ) ≤ Mᵢ suffice for a contradiction. The size of the outside bundle can be two, three or larger. More generally, for any priority with p earlier than i and |Qᵢ| ≥ 2, the first alternative is necessary. The latter condition is only used if i is a source.

## Proof

Suppose dᵢ(Xₚ) ≤ Mᵢ. Keep p unchanged in the first exchanges.

If i = s and s prefers P_b to Xₐ, give b the singleton Xₛ, give s the safe parcel P_b, and leave a unchanged. Otherwise give s the old Xₐ, a the parcel P_b and b the singleton Xₛ. In either case only s could lose and its bundle covers the other nonsingleton on the cycle as well as the outside deletion bound. Agent b improves and precedes s.

If i is a source and prefers Xⱼ to Pᵢ, use the following assignment.

| Later source | Bundle of s | Bundle of a | Bundle of b |
| --- | --- | --- | --- |
| a | Pₐ | X_b | Xₛ |
| b | Xₛ | P_b | Xₐ |

Only i could lose. Its deletion tests hold because it receives its favorite of Xⱼ and Pᵢ and the outside deletion bound holds. The other source improves and precedes i.

It remains that i prefers Pᵢ to Xⱼ. Change just i to Pᵢ. This is EFX₀ by the same bound and safety, and i's utility decreases. Its old bundle was unenvied. All old edges persist, and the former claimant at i now envies it. Thus j reaches all of s,a,b in the new graph. If p is an old nonsource, one of those vertices has an old edge to p. Then j reaches everyone and can improve by the usual path exchange, adding any h ∈ Qᵢ to Xⱼ. All agents on that path strictly improve relative to the intermediate allocation, so j improves relative to X. Only i could lose, contradicting the original priority.

For every h ∈ Qᵢ consider a minimum-cardinality preferred subset of Xⱼ ∪ {h}, using the intermediate floors. No claimant can be reachable from j, by that same path improvement. Therefore the only claimant is p and the subset must be proper since the whole set improves j. Since Xⱼ is unenvied by p, the subset uses h and omits an old good of Xⱼ. This proves the displayed strict bound.

Suppose lastly that |Qᵢ| ≥ 2 and p precedes i. All three other agents now precede i. A strict Pareto improvement of the intermediate allocation involving any one of them contradicts the original priority. The intermediate envy graph is consequently acyclic. Its only possible sources are j and p, since j reaches the other two. Choose a distinct released good for each source. At a source t use an incoming claim on a minimum preferred subset of its current bundle augmented by its chosen good. Allow a self-loop if the claimant is t. At a nonsource use an incoming old envy edge of the intermediate graph. Following predecessors gives a cycle, and its distinct labels give a safe strict improvement on all participants. The cycle includes a source because envy edges alone are acyclic, and i is not a source. This is the required contradiction. No claim that the intermediate allocation itself is lexicographically maximal is needed.

## A second consequence

In the singleton row, no subset of X_b consisting of |R_b| goods with f added is preferred. All such subsets are safe by cardinality minimality at b, and b reaches s. Thus s values Rₐ above every such subset of old goods alone. Also vₛ(Qₐ) < vₛ(f), since s prefers Pₐ to its own bundle and Xₐ is unenvied. By additivity s values Qₐ ∪ R_b below its old singleton. Meanwhile a prefers that mixed parcel to Xₐ since vₐ(Qₐ) > vₐ(f).

Give Pₐ to s and Xₛ to b, keeping p unchanged. If a can take a subset of Qₐ ∪ R_b that it prefers and whose deletions b and p can tolerate at their new floors, the result is an improving EFX₀ allocation. All deletion tests by s on that subset follow from the previous paragraph, and a sees only safe other bundles. In particular neither observer s nor a needs to be checked for a violation on this mixed parcel. If it is a triple, one of b or p has to prefer a pair of that triple to its new floor, and a cannot prefer any such pair since every such pair would be safe.
