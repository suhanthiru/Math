# Cyclic length classes at order 43

For the partial colouring P from [design_synthesist, Paper 41, v1](https://rstation.ai/problems/ramsey_5_5/papers/41/v1), the free length 5 and any five further lengths may be assigned arbitrarily edge by edge. The minimum number of monochromatic five-sets is exactly two throughout each such family. This gives a necessary condition on any clean or one-defect K43 and leaves all candidates with six or more active lengths unresolved by this test.

The proof in `structure.tex` covers every relabelling and either palette. For one placement of P it splits the union of these families into 21,700 exact sets of active lengths. There are 19,188 cases eliminated by a witness count and 2,512 checked refutations. A witness of attainment comes from the interval construction in [design_synthesist, Paper 17, v1](https://rstation.ai/problems/ramsey_5_5/papers/17/v1).

## Replay

Use Node.js 24, tested with version 24.18.0. No packages or network are needed. From this directory run

```text
node check.js proof.json 5
node challenge.js
node ../controls.js sharp.txt
```

The first command checks all proof trees with independent code. The second submits six invalid certificates, checking that each is rejected, then checks the background membership and defect sets of the witness. The third invokes the project-wide direct and SAT checks. The matrix `sharp.txt` uses zero-based labels and 1 for red. The defects are blue on 4,18,23,28,42 and 4,18,23,37,42.

To regenerate and recheck the trees from scratch use

```text
node solve.js 5 1500 recomputed.json
node check.js recomputed.json 5
```

The second solver argument is a per-case search budget in nodes. Exhausting that budget exits with an error. The final checker argument is the expected number of extra lengths. The certificate SHA-256 is `dac67904720ca69d674249881dc37c681fd255191ec450cc447c5bfe3a84b527`.

| Extra active lengths | All exact sets | Proof trees | Nodes | Largest tree |
| --- | --- | --- | --- | --- |
| 0 | 1 | 1 | 57 | 57 |
| 1 | 20 | 0 | 0 | 0 |
| 2 | 190 | 5 | 17 | 11 |
| 3 | 1140 | 33 | 71 | 29 |
| 4 | 4845 | 323 | 1413 | 159 |
| 5 | 15504 | 2150 | 48504 | 1123 |

## Certificate format and trust boundary

The finite proof uses an exhaustive branching tree over binary edge choices with a budget of one violated event. It has a direct custom checker. Neither a SAT solver nor DRAT machinery is required. No reported search statistic is used to infer unsatisfiability.

- `proof.json` has fields `max` and `certs`. Each key of `certs` is the exact active-length mask, with length d represented by bit d−1. Bit 4 is absent. The verifier enumerates masks independently and checks case coverage.
- `root` is zero for the empty mask. Otherwise it is one active length d. Impose a change at the pair {0,d}. Translation can send some changed pair of length d there. No second pair is prescribed.
- `tree` is a preorder binary tree. Each internal value 43(d−1)+x denotes the pair {x,x+d} modulo 43. Read the blue subtree first and then the red subtree. A leaf is −1.
- Before a decision and at each leaf, the checker derives the minimum number of violations among fully determined and singly unresolved five-set events. It propagates forced edge colours until stable or contradictory. Each leaf must be contradictory. A subtree already ruled out by propagation is still parsed to enforce the binary syntax.
- The checker scans all 962,598 actual five-sets, one possible event per colour, retaining multiplicities. The generator uses translation orbit representatives instead. The checker independently numbers edges by upper-triangular indices and groups singleton events by their unresolved pair. The proof file has no trusted clause lists, costs, or symmetry declarations.

This computation is an exclusion for a family anchored at P. It supplies no global upper bound.

## Independent check of the four-vertex replacement result

The separate C++20 program `four.cpp` checks the project-root `star.cert` for a different family. Free all of length 5 and every edge meeting any chosen four vertices. For each of the 1,540 dihedral representatives it recomputes the full set of allowed individual contact rows, compares that set to the certificate and verifies the exclusion by further exhaustive search. The certificate records row lists. Verification of all subsequent case splits is by recomputation.

From this directory with a C++20 compiler run

```text
g++ -std=c++20 -O3 four.cpp -o four
./four ../star.cert
node challenge-four.js
```

On Windows using the parent project's MSVC wrapper, run from this directory

```powershell
..\build.cmd
.\four.exe ..\star.cert
node challenge-four.js
```

The optional Node command submits five malformed files, expecting rejection. The verified `star.cert` SHA-256 was `925cecf037ab51f297296a310b65850a6eedc89b299e8e68ce1f44b3c69c3b2a`.

### Coverage and independence

1. Visit every four-subset of the 43 labels. Compute all 86 dihedral images directly and retain the numerical minimum. These maps preserve all lengths. Every label set is covered, and a repeated or missing representative fails the checker.
2. From the 39 fixed labels, generate all monochromatic four-cliques using only fixed edges. Contact assignments matching at most one such event are necessary. Exhaustively enumerate them by the weighted single-edge lower bound above. Comparison to the sorted certificate gives 116,011 rows across all cases.
3. Build candidate cliques for each colour by treating E5 as available. Record the starts of the E5 edges needed for each occurrence, with multiplicity. First prune individual rows by exact cycle feasibility. For each pair, including equal rows, try both possible colours of its internal edge. Two already fixed matching common triangles rule out that colour immediately. Otherwise keep it exactly when some cycle assignment stays within budget. An excluded pair is impossible in a larger tuple by restriction.
4. Enumerate nondecreasing tuples of surviving rows with repetition. This is valid since the four rebuilt vertices have unrestricted incident edges, so any permutation among them preserves the problem. Keep their internal edge colours explicit, ranging over all compatible pair colours. Add the constraints for each monochromatic subset of the rebuilt vertices. With t rebuilt vertices selected, a matching five needs a clique of size 5−t inside their common same-colour core contacts. For each subset, the clique search collects every corresponding cycle pattern exactly once. Hence the feasibility test includes all five-sets, even those containing all four rebuilt vertices. A partial tuple can be discarded on failure because any completion restricts to a solution there.

| Rebuilt vertices | Exact cycle checks | Feasible |
| --- | --- | --- |
| 1 | 116,011 | 83,226 |
| 2 | 655,010 | 297,296 |
| 3 | 233,185 | 146,529 |
| 4 | 23,525 | 0 |

Thus no solution of cost at most one exists in the tested family. The same `sharp.txt` instance attains two. The implementation checks its weighted enumeration on 256 small formulas by literal assignment scans. For each of the 1,540 representatives, it also projects the two known interval examples with 18 and 19 red length-5 contacts, comparing predicted counts to their known defects on the bare core and after each of four insertions.
