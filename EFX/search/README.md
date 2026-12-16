# Ten goods, two agents with a common strict favorite

These are finite search traces. Neither run proves that an EFX₀ allocation always exists. Neither found a counterexample.

## Search domain

Index agents by 0–3 and goods by 0–9. All 40 entries are positive. Good 0 is strictly best for both agents 0 and 1. Agent 0's entries are nonincreasing in the labels. There are no other restrictions on rankings or relative values. In particular, goods are arbitrary and need not be of three types.

This is sufficient for a counterexample search over all nonnegative additive profiles of this size, by the following reductions.

1. Suppose a nonnegative instance has no complete EFX₀ allocation. Each of the finitely many allocations has a strictly failing inequality. Keep one such inequality per allocation. These strict inequalities persist on an open neighborhood, which contains positive rational profiles with unique row maxima. This handles zeros and ties without changing the strong convention.
2. Four distinct maxima would give a complete EFX₀ allocation. Allocate the remaining six goods by the known small-instance theorem (e.g. [Alkassar, Fouz and Mehlhorn, Theorem 1](https://arxiv.org/html/2608.08590v1)), then give everyone their favorite. If the deleted good is residual, use residual EFX₀ and compare the two favorites from the observer's perspective. If it is the favorite, delete any residual good in that target and pay for it with the observer's own favorite. If the target has no residual goods, the comparison is immediate. This argument also works for any matching among tied favorites.
3. Thus some two agents have the same unique favorite. Relabel them 0 and 1, relabel their common favorite 0, and sort the other labels by agent 0. These permutations preserve all comparisons. No other restrictions on the candidate profile are necessary.

## Exact arithmetic and refinement

Z3 solves quantifier-free linear real arithmetic. Every entry is at least one, and the two favorite gaps are at least one. For each blocking allocation A the next profile has to satisfy at least one inequality

    v_i(A_j minus g) ≥ v_i(A_i) + 1       (i ≠ j, g in A_j).

Empty and singleton targets cannot give strict failures for nonnegative values. Unit margins are equivalent to strict feasibility here because all constraints before imposing margins are homogeneous. Scale any strictly feasible solution by the reciprocal of its smallest required positive gap if needed. There are finitely many constraints in each solve. Thus a real counterexample in the relabeled domain could never be excluded by any block. All generated Z3 values are rationals. The implementation multiplies each row by its own positive common denominator and uses Python integers for comparisons. Each JSON record lists the resulting rows followed by ownership strings. Character g is the owner of good g.

For ten strictly positive goods no EFX₀ allocation can have an empty bundle. An empty agent could compare with a bundle of size at least two, which retains positive value after a deletion. The oracle therefore enumerates unordered partitions into four nonempty bundles. At each step, fixing the bundle containing the least unused label gives a unique order on any such partition. Recursing over all possible companion subsets with enough remaining goods gives exactly 34,105 partitions. Each partition is tested for assignments to the four agents. An agent can take a bundle if and only if its value is at least the maximum, over all four bundles, of total value minus smallest item value. Including the agent's own candidate bundle is harmless by nonnegativity. The eligibility masks allow early rejection if one agent has no option or one bundle cannot be assigned to anyone. Every other partition is tested over the 24 bijections until the batch limit is reached.

A second, literal test uses lists of goods and every possible deletion, bypassing the partition and eligibility code. It verifies each returned allocation. If the oracle ever returns no hit, this second method runs over all 1,048,576 labeled ownership strings, including empty bundles, before reporting a survivor. No survivor arose here. As a separate test, ten_oracle_test.py compared both full solution sets on rounds 1 and 29 of ten.jsonl. They agreed exactly with 78,960 and 1,720 allocations respectively.

## Saved runs

| Trace | Seed | Batch | Profiles | Allocations blocked | Earlier blocks checked on later profiles | Termination |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| ten.jsonl | 17 | 8 | 73 | 584 | 21,024 | Z3 returned unknown (canceled), 15 s per call |
| single.jsonl | 311 | 1 | 256 | 256 | 32,640 | 256-round budget reached |

There are 328 distinct profiles after dividing each row by its entry for good 0. The two runs started at the same profile. All 840 ownership strings are distinct. Each blocked allocation was EFX₀ at the recorded profile. The replay verifies every earlier block at every later recorded profile of its own run. It does not rely on any solver conclusion for these traces.

## Reproduction

Run from the EFX directory. Substitute the local Python executable as appropriate. Only fresh searches need Z3. The original runs used CPython 3.12.14 and z3-solver 5.5.0.0.

    python ten_search.py --replay search/ten.jsonl
    python ten_search.py --replay search/single.jsonl
    python ten_oracle_test.py

For new traces use fresh paths. Search timing, solver versions and machine load can change the stopping round and the solver's models. The seed shuffles the sequence of partitions.

    python ten_search.py --run search/replicate-ten.jsonl --seed 17 --batch 8 --rounds 500 --timeout 15000
    python ten_search.py --run search/replicate-single.jsonl --seed 311 --batch 1 --rounds 256 --timeout 5000
