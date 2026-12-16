# Stronger arbitrary-transition lemma and two center bounds

This supersedes the first version in girth.md. The notion of a circuit, the dummy split and the matching argument there are unchanged.

## Parity lemma

Let H be simple and 4-regular, without cuts below 4. Fix any pairing Q at each vertex of H. There is a distribution on even subgraphs F of H, symmetric under complementation, whose odd-port law at each vertex belongs to the convex hull of U and S(h,1/6) with h different from Q. In particular each edge has probability 1/2 and every vertex is isolated with probability at most 1/12. This claim is about parity only. It imposes no connectivity requirement yet.

Use the circuits prescribed by Q. At each original vertex v let Y_v be the indicator that a bit changes on both passages at v. At a nonrepeated vertex choose Y_v by the matching construction on the auxiliary multigraph of circuits split at all noninterleaving repeated chords. At noninterleaving repeated vertices use independent Bernoulli(2/3) variables. These are independent also of that matching construction. Use one independent fair initial phase per original circuit. Nonrepeated vertices have the three difference probabilities (2/3,1/2,1/2) and empty/full mass 1/6. Repeated chords crossing none have an open-interval XOR supplied by a dummy link independently of their own bit. Their three difference probabilities are (2/3,2/3,4/9) in suitable order, and empty/full mass 1/9.

For all remaining repeated chords, form their interlacement graph. Two vertices are adjacent if the corresponding chords cross. It has no isolated vertices. Partition its vertices into groups, each inducing a star with at least one leaf or a triangle. Indeed an inclusion-minimal edge cover consists of stars, since any edge with both endpoints covered elsewhere can be removed. If two leaves are adjacent and there are at least three leaves, split that pair off. If the two remaining leaves are adjacent the group is a triangle. This procedure only disregards edges between groups.

Choose independent groups of bits, also independent of all earlier random choices. In a star give the center a Bernoulli(2/3) bit, and conditionally independently give each leaf a Bernoulli(1/2) bit if the center bit is 0, and a Bernoulli(3/4) bit if it is 1. In a triangle choose respectively one, two or three ones with probabilities 1/4,1/2,1/4, uniformly at fixed size. In either case each bit has probability 2/3 of being 1. At a star leaf conditioned on zero the center is fair, and at the center conditioned on zero the parity of its leaves is fair. At a triangle vertex conditioned on zero, the parity of the other two bits is fair (the event of this bit being 0 and exactly one other bit being 1 has probability 1/6).

Moreover every nonempty group XOR has probability in [1/3,2/3] of being 1. For a star, the expectation of its sign for an XOR containing k>0 leaves, with or without the center, has absolute value (2/3)2^{-k}. For a triangle the two- and three-bit XORs are fair. For a repeated vertex v in one of these groups the open-interval XOR L between its occurrences includes exactly the bits of its neighbors within the group, together with independent data from outside it. So L and L xor Y_v are both nonempty group XORs up to independent noise, and L conditional on Y_v=0 is fair. It follows that the three difference probabilities have value 2/3 on Q and at most 2/3 on the other two pairings. The empty/full mass is 1/6. All other masks occur in complementary pairs by the fair phases. These assertions prove the lemma by the interface algebra in protocol.md.

This distribution has a polynomial-size realization. As in girth.md preserve only the star marginals while combining independent XOR increments. A star group can be handled by two branches according to the center bit and sequential updates for its leaves, followed by merging and support reduction. A triangle has seven admissible patterns. All circuit phases and orientation contributions are binary linear, and the two center branches are pruned separately until all leaves of that group have been processed. Rational support reduction can be implemented by basic feasible solutions for the target marginals, whose bit sizes remain polynomial by the bounded-size 0/1 systems and common denominators of the original independent factors.

## First center theorem, cyclic cuts at least 20

Use the expected rank test from girth.md, writing B for the free edges, and S for a connected block of B, b=|delta(S)|, d=|delta(S) intersect F|. The allowance is b/24. Charge (b-d)/20 to each block, except that an isolated quotient block inducing a tree is charged at least 1. In any such tree F has no incident edge and the event has probability at most 1/12. The expected charge is therefore at most
\[
  b/40+(1-b/20)_+/12\ \le\ b/24
\]
for b>=4. If B spans there is nothing to check. Any remaining component of the graph on blocks has a cycle in H. Indeed a nonisolated component in the quotient contains a cycle by even degrees, which lifts through paths in its disjoint connected blocks. If two or more components contain cycles, each has at least 20 crossing edges by the hypothesis, all absent from F. These are counted by its charges. If there is only one such component omit that one. Thus the expected rank inequality holds. This proves a 4/3 bound for a central piece with no cut below 20 separating cycles. It can be surrounded by any admissible rooted pieces.

## Second center theorem, girth at least 11 and cyclic cuts at least 16

Use the same partition notation. If the rank inequality fails, choose a partition maximizing expected component count minus the allowance. Complete all blocks internally. No two distinct blocks can be joined by more than six H-edges. Otherwise merge the pair. Their probability of being disconnected after sampling F is at most 1/2, since any one joining edge has marginal 1/2. Merging saves strictly more than 1/2 of the allowance. This contradicts maximality. We may suppose there is more than one block.

Call a block cyclic if it contains a cycle, and otherwise a tree. At most one cyclic block has b<16. If present, ignore its component and give that block zero charge. A cyclic block with b>=16 receives charge
\[
  1-2d/(3b).
\]
It has expectation 2/3<=b/24 and is always at least 1/3.

For a tree block of size s let c be the number of its edges to cyclic blocks and D the number of these selected in F. Charge 1 if d=0, D/24 if D>0, and min(1,s/11) otherwise. Here b=2s+2 and Pr[d=0]<=1/12. For c=0, the expected charge is at most 1/12+(11/12)s/11=(s+1)/12. For c>=b-1, even d forbids a nonzero d with D=0. The expectation is at most 1/12+c/48 <= (s+1)/12. For 1<=c<=2s, Pr[D=0]<=1/2 by a single edge. With a=min(1,s/11), the expectation is at most
\[
  c/48 + (1-a)/12+a/2 \le s/24+1/12+5s/132\le(s+1)/12.
\]

Now count components other than the possible ignored one. With no cyclic blocks they are isolated or use at least 11 vertices by the lifted cycle argument. With exactly one cyclic block its d crossing edges are all supplied by the D-charges on trees, paying at least d/24>=2d/(3b). With two cyclic blocks, the same calculation pays all their incidences going to trees, and there are at most six edges between them. The net charge is at least 2-12/24>=1. With three or more the 1/3 per cyclic block suffices. This proves the expected rank test and the second theorem.

Both theorems allow arbitrary port bijections, all binary nodes, all proved rooted line graphs, and all finite certified rooted pieces below the central piece. Only the central piece needs the stated large-cut condition.
