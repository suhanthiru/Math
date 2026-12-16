# Research record, 15 December 2026

## Scope

The target is the conjecture on finite connected simple cubic graphs.
The argument gives the stronger minimum-resistance statement with
degree-three endpoints for all connected simple subcubic graphs outside
the two exceptions. The human proof and finite tables are in paper.
The Lean project in formal checks the general theorem and both exclusions
as well as the refinements at cuts. The optional Mathlib interface presents
the exact metric statement on SimpleGraph. The computations on graphs of
bounded order are separate from the proof. No priority claim is intended.

## Sources and checks

Read Gastineau–Togni, arXiv 1711.10906v1 (2019 journal DOI
10.1016/j.dam.2018.12.035), especially introduction, §§2–3, and
Hou–Wang–Yang (full author version 2502.16962v2, publisher record DOI
10.1016/j.dam.2025.08.062, DAM 379 (2026) 332–338). The 22-vertex report
is immediately before Corollary 3.5 of GT. It covers simple connected
cubic graphs by the first sentence of their introduction, with no
bridgelessness qualification. Their computation is not a premise here.
The full proof on claw-free graphs uses a bridge tree, a two-factor and
expansions into triangles and diamonds. Looked up HLL and both
Fouquet–Vanherpe preprints 0809.4747, 1201.5988, including the switch
in Lemma 6, the earlier induced matching theorem and its degree condition.

Searched title, author and sequence variants with Petersen/Tietze,
snarks, resistance, distance and partial edge-colorings. OpenAlex
identified 29 citing works of W2963701642 (GT) and zero listed citations
of W4414154990 (HWY) at the check. Checked unrelated 2026 papers on
(1^j,2^k), vertex packing and total coloring separately. No later general
resolution or stronger comparable result located. These indexes can miss
work. No authors were contacted.

## Computation

* Exact SAT checker with four variables per edge. Independent subset
  search, all connected subcubic atlas graphs through 7 of positive size
  plus cubic representatives through 12, three constraints per input.
  Check the two exception proofs by parsing graph6 directly, reconstructing
  each CNF and checking RUP. See log/unsat.txt and log/exact.txt.
* Independent inductive construction of C4,C6,...,C18, labeled DP mass
  check, VF2 and BLISS. Bridge sides through 19 with explicit colorings
  rechecked by separate Python. The side occurrences are not counts
  modulo isomorphism. Cubic order 24 with a bridge is covered.
* Finite classification. An initial symmetry-breaking filter for equal
  lengths incorrectly compared an ordered pair of normalized support sets
  against arbitrary rotations after interchange. The rooted-link recursion
  found two omitted classes, 0-142 and 0-25164. Corrected the first filter
  in src/pairs.py. Three ways of enumerating now agree with the Lean
  kernel computation, including all 310 words. A chord test also revealed
  that an old local coloring need not extend with a chord fixed at color
  zero. The final table handles all 33 chord variants, including those
  containing triangles that a preliminary reduction could exclude.
* The 0-142 row forced a stronger induction. In the smaller graph a
  special edge at a new degree-two vertex could not be lifted. A free
  switch at a private leaf and the two-step spacing lemma prevent
  choosing any edge touching such a vertex, fixing that issue.
* The working subcubic conjecture was stress-tested by computing
  unrestricted resistance via deletion and then imposing both packing and
  endpoint restrictions (src/study.rs). Included cubic through 18, connected
  one-edge deletions through 16, two-edge deletions through 14, and sides
  through 19. The extra clearance at a single degree-two vertex passed these tests,
  motivating the subsequent rooted theorem.
* Formal finite checks use Lean 4.24.0 and Std only. The proof of
  classification uses induction and decide +kernel. The local certificate
  checks compute endpoint distances, boundary compatibility, permutations,
  and the expansions directly.

## From the experiment to the proof

The classified dense pairs were the last obstruction in the proof for
one ordinary defect cycle per deletion. Prescribing absent colors meant
that a switch reaching a leaf could no longer be used to improve the rank
sum. Such switches still contradict an unrestricted minimum if they fill
an edge. This distinction lets one keep marks on the lower cycles and
block them during selection. A triangle meeting another cycle can be
projected by changing only a spoke at a contact.

The root experiment suggested forbidding the closed neighborhood of one
deficient vertex as well. A marked root can shorten the available path to
two vertices, and a neighboring position on a different cycle can sit
in the only unlinked gap. The six-cycle interchange, the double switch at
a mark, a reversal of one earlier choice, and four gap words handle these
issues. For the joint theorem a rank-preserving interchange at a center
puts the root on a cycle without changing the prescribed leaf colors.
Three temporary switches handle a triangle carrying the root. On the
seven-vertex triangle test either duplicate can be dropped from the
attachments provided that the pinned one is kept. The proof only needs
the first two colors to differ.

The tests retain colors of a minimum input while enforcing these extra
distances, even on nonbridge deletions when resistance stays unchanged.
The examples in the manuscript explain the need for the restriction on
the number of protected roots. The full core proof is in Lean 4.24.0
with kernel evaluation, and the Mathlib files also prove sharpness on
Petersen inflations of cubic graphs.

## Size of a minimum fourth class

The seven extremal bridge graphs led to the inequality 3r(G) ≤ |E| − |V| + 1 and the classification of the first two possibilities for the difference. I compared this to the odd-girth bound in Fouquet–Vanherpe, arXiv 1102.5523. An additional search of SciSpace covered later packing edge-coloring results, parsimonious edge-coloring of subcubic graphs and upper bounds for resistance. The counting argument chooses an optimal coloring maximizing marks. The selection theorem maximizes color rank. The stress test in log/rank.txt includes all degrees-two-and-three inputs through order 16. SHA-256 checks and the clean Lean replay serve different purposes. The latter rechecks the declarations in the Lean kernel. The replay required avoiding private helper name collisions between two pairs of modules. The final 3,293 normalized names are distinct.

## Methodological point

A restriction of a proper edge coloring after deleting edges need not obey
the original graph distance bound if it only checked distances in the
deletion graph. All the checks and the proof measure distances in the
original graph. Similarly, results about oddness or minimum two-factors
do not imply facts about resistance without an argument. The proof uses
minimum partial colorings throughout, even on graphs with bridges.
