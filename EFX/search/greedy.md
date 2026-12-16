# Sharp rank test for a ten-good picking sequence

Take four possibly different decreasing rank lists with ties allowed, all nonnegative. For each agent let xₖ denote that agent's kth largest single-good value. Resolve ties by any fixed order in that row. The sequence **A B B A C D C D D C**, each taking a favorite remaining good, guarantees EFX₀ under *every independent assignment of those rank lists to named goods and every tie order* exactly when the following hold.

* A has no restriction.
* B satisfies x₁ ≤ x₂ + x₃.
* C satisfies x₁ ≤ x₅ + x₇ + x₁₀.
* D satisfies x₁ ≤ x₈ + x₉ + min{ xₚ − xₚ₊₁ | 2 ≤ p ≤ 6 }.

For existence one may choose any permutation of the four roles. This covers shared favorites without making their identity part of the test. For example, a common unique favorite is allowed with A arbitrary below its maximum, B valued 10,6,4 then seven zeros, C valued 12 then nine 4s, and D valued 10 then nine 5s. The remaining goods can be ranked independently. The sharpness concerns this one sequence with fixed roles and arbitrary relabelings.

## Proof

A pick at turn t has value at least xₜ and is weakly preferred to every later pick by the choosing agent. A and B thus cover every pair of C or D's goods. A also covers either B good. B's bound covers either A good. C's bound covers all earlier singletons, and picks 5 and 7 cover any pair among picks 6, 8, 9. D covers earlier singletons because its own value is at least x₆+x₈+x₉ ≥ x₁+x₇ by the p=6 inequality.

Let p be the rank in D's order taken at turn 6, so p ≤ 6. Either later C good is worth at most xₚ₊₁ to D. For p ≥ 2 every C pair is thus worth at most x₁+xₚ₊₁, covered by D's bound and picks 6, 8, 9. If p=1 the pair is worth at most x₂+x₃, while x₁+x₈+x₉ ≥ x₂+x₈+x₉ ≥ x₁+x₃ ≥ x₂+x₃.

For necessity take identical item rankings across agents to realize the B and C conditions by comparison against A's first good. For any p in 2 through 6 let the first four picks take, in D's ranking, the four ranks of {2,…,7} other than p,p+1. Let the last six picks take ranks 1,p,p+1,8,9,10 in order. These picks are greedy for D and can be forced for everyone else by giving the others the indicated chronological ranking. D's comparison with C after removing pick 10 is exactly the p inequality. Tied values allow the indicated tie order. This proves necessity with the stated quantifiers.

## Independent finite check

Run 'python search/greedy.py' from EFX. The program enumerates every chronological order of item ranks consistent with each observer's greedy turns. The other turns range over all remaining choices. Each such order can actually occur by ranking items in chronological order for the other agents. For each deletion, write the difference between own value and target remainder as a linear form d·x. The coefficient prefixes Dₖ satisfy d·x = Σ Dₖ (xₖ−xₖ₊₁) with x₁₁ = 0. Prefix dominance therefore implies pointwise dominance on every decreasing nonnegative list. The program checks that each difference dominates either zero or one of the displayed lower bounds in this prefix order, and that each displayed bound itself occurs. The four enumerations cover 374,400 observer orders. Output is in greedy.txt.
