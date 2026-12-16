# Literature and scope record

Search conducted on 15 December 2026. The purpose was to establish the exact
problem, identify earlier results that bear on the proofs, and look for
overlap before making any priority claim. This is a record of the sources
located and the parts that could be checked. It cannot establish priority.
No author was contacted.

## The two specified papers

* Davide Mattiolo, [On removable edge subsets in graphs with a nowhere-zero
  4-flow](https://arxiv.org/abs/2511.01556),
  [full text](https://arxiv.org/pdf/2511.01556), v1. Read in full.
  Theorem 1.1 gives the classical cubic equivalences. Theorem 1.2
  deletes at most one sixth of the edges to leave a nowhere-zero
  **3**-flow. The proof uses a flow-continuous map into the edges of
  the complete graph of order four and pulls back flows omitting one edge.
  Conjecture 1.6 is the single-edge problem and Corollary 1.7 includes
  the bipartite cubic case. The nonbipartite cubic case of the set bound
  automatically has a nonempty set because the original graph has no
  nowhere-zero 3-flow. The two-vertex graph with three parallel edges has
  a removable edge but has fewer than six edges. On that graph one must
  not attach the nonemptiness assertion to the one-sixth bound. The
  manuscript proves the bipartite assertion independently.
* Yilun Luo, Rong-Xia Hao and Cun-Quan Zhang, [Removable edges and stability
  of 4-flow](https://doi.org/10.1016/j.disc.2026.115233), Discrete
  Mathematics 349 (10), 115233 (2026).
  [Publisher preview](https://www.sciencedirect.com/science/article/abs/pii/S0012365X26002578).
  [Article landing page with introduction](https://www.sciencedirect.com/science/article/pii/S0012365X26002578).
  **Partial access only.** The abstract, introduction, and available
  section previews were read. No accessible full text was found via the
  DOI, article number, publisher, author pages, title searches,
  [OpenAlex record](https://openalex.org/W7162395732), SciSpace,
  Undermind, or a search of the connected Drive. No paywall was bypassed.
  The preview supports the following readings.
  * Conjecture 1.1 is the suppression question. Conjecture 1.2 asks
    for some coloring with a chord of a two-color circuit. Lemma 1.3
    gives the sufficient implication for the chord. Conjecture 1.4
    concerns the two existence assertions. It makes no edge-by-edge
    claim that the 12-vertex witness would disprove.
  * Theorem 1.6 gives the chord assertion in the Petersen-minor-free
    case. For the problem here one already assumes a Tait coloring.
    Theorem 4.1 gives that assertion for Tait-colorable cubic graphs of
    girth at most seven. The visible beginning of its proof rules out
    a color occurring once on a shortest circuit.
  * Theorem 5.1(1) gives an implication from existence with one removable
    edge to existence with none. The remainder of the classification
    preview is truncated. No reduction in the manuscript relies on it.
    The visible text reaches the heading of Conjecture 6.1 without
    its statement. We draw no conclusion about that question.
  * The abstract refers to induced paths when describing suppression.
    Our convention replaces series paths with degree-two internal
    vertices, keeping the new edge even when its endpoints are already
    joined. The local conservation proof fixes this point independently
    of any terminology in the unavailable text.

## Problem statements and related results

* A. Hoffmann-Ostenhof, [3-Edge-Coloring Conjecture](https://www.openproblemgarden.org/op/3_edge_coloring_conjecture)
  and [Black and White Cycle Conjecture](https://www.openproblemgarden.org/op/black_and_white_cycle_conjecture).
  The earlier coloring formulation specifies a connected graph of
  order greater than two. The later problem requests both a circuit of
  removable edges and the absence of a circuit of nonremovable edges.
  The local short-circuit theorem establishes only a length-restricted
  part of the latter condition. A circuit of individually removable
  edges would not mean that they can all be deleted simultaneously.
* J. Goedgebeur, J. Renders and S. Van Overberghe,
  [Generation of Cycle Permutation Graphs and Permutation Snarks](https://arxiv.org/abs/2411.12606),
  [journal article](https://doi.org/10.1090/mcom/4247).
  The paper studies cubic graphs with two chordless circuits forming
  a 2-factor. Our count of graphs admitting such a factor agrees by
  order through 22 with Table 1, including the order-six case noted
  there. The non-Hamiltonian counts agree with Table 2. Related
  searches covered perfect matching cuts, multiple permutation
  factors, adjacency eigenvalue multiplicities, and Smith parity
  with prescribed edges. I did not locate the two-circuit parity
  identity of the manuscript in this search.
* A. Diwan, [Chords of 2-factors in planar cubic bridgeless graphs](https://arxiv.org/abs/2110.12584),
  [journal version](https://doi.org/10.1007/s00373-022-02583-y).
  See the introduction, especially page 2 of the preprint, for the
  two-color chord question and discussion of bipartite graphs and
  unrestricted 2-factors. Accordingly we do not attribute the first
  appearance of the chord question to the 2026 paper.
* R. Häggkvist,
  [Ear decompositions of a cubic bridgeless graph and near P4-decompositions of its deck](https://doi.org/10.1016/j.endm.2009.07.032).
  The bipartite edge dichotomy using an AB-factor gives the chord
  assertion for an edge outside two-edge cuts. We give a directed
  proof and use the cut structure to deduce both cycle conditions.
* D. Mattiolo, P. Negrini and S. M. C. Pagani,
  [Cyclically 5-edge-connected snarks with resistance 2 and flow resistance n](https://arxiv.org/abs/2604.22501).
  Lemmas 3.1–3.3 describe related five-port pieces. In particular,
  equality on two distinguished ports is useful in building snarks.
  The search here required extra extension tests for all internal
  deletions and was used to prescribe the black components in
  graphs admitting a Tait coloring.
* M. A. Fiol, G. Mazzuoccolo and E. Steffen,
  [Measures of edge-uncolorability of cubic graphs](https://doi.org/10.37236/6848).
  The proof of Theorem 30 on criticality uses the related two-odd-circuit
  phenomenon. We give the per-edge parity criterion directly, including
  its even-factor case and the reverse construction.
* A. K. Mallik, A. A. Diwan and N. Kothari,
  [Extremal minimal bipartite matching covered graphs](https://arxiv.org/abs/2404.06445).
  The directed ear inequality is related to their degree-two bound,
  Corollary 3.5. It is proved directly in the manuscript so that all
  needed directed hypotheses can be checked.
* N. Alon, S. Hoory and N. Linial,
  [The Moore bound for irregular graphs](https://doi.org/10.1007/s003730200002).
  The subcubic calculation in the manuscript uses integer interpolation
  for the number of binary branches on a nonbacktracking walk.
* C. M. de la Cruz and M. A. Pizaña,
  [On cages and choosing with symmetries](https://doi.org/10.37236/14471)
  and the [earlier conference paper](https://xamanek.izt.uam.mx/map/papers/onchoosingEA4.pdf).
  The improved bounds of 262 for girth 14 and 388 for girth 15 use
  this external result.
  The elementary bound of 254 and the structural proofs stand independently.
* A. G. Thomason, [Hamiltonian cycles and uniquely edge colourable graphs](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf).
  Smith's parity theorem, with Thomason's path proof, directly yields
  both cycle conclusions in the Hamiltonian case using two distinct
  Hamiltonian circuits.
* B. Alspach, Y.-P. Liu and C.-Q. Zhang,
  [Nowhere-zero 4-flows and Cayley graphs on solvable groups](https://doi.org/10.1137/S0895480193258017),
  [author-hosted text](https://www.math.wvu.edu/~cqzhang/Publication-files/my-paper/SIAM-1996-4-flow-Solvable.pdf).
  Theorem 2.2 concerns the initial coloring. Their final construction
  uses a four-cycle on an abelian normal subgroup to change the matching.
  The manuscript credits this precursor to the odd-order transversal
  argument. The even-order inverse-pair proof compares two different
  spacings and also handles nongeneric subgroup intersections.
* R. Nedela and M. Škoviera, [Decompositions and reductions of snarks](https://onlinelibrary.wiley.com/doi/abs/10.1002/%28SICI%291097-0118%28199607%2922%3A3%3C253%3A%3AAID-JGT6%3E3.0.CO%3B2-L),
  as discussed on page 52 of M. Chladný and M. Škoviera,
  [Factorisation of Snarks](https://doi.org/10.37236/304).
  The condition that a cyclic five-edge cut must isolate a pentagon
  occurs in their decomposition theory for critical snarks. The
  marked-vertex reduction here keeps a Tait coloring and bounds how
  many vertex stars are needed to cover the removable edges.
* M. Kochol, [Snarks without small cycles](https://doi.org/10.1006/jctb.1996.0032),
  and J. Mazák, J. Rajník and M. Škoviera,
  [Strictly critical snarks with girth or cyclic connectivity equal to 6](https://arxiv.org/abs/2406.16618).
  We use superposition with pieces transmitting a nonzero sum
  between two triples. See Section 4 of the latter for proper
  superedges and junctions. The six-port piece in the supplement
  was selected to support flow extension after internal and external
  deletions as well.
* J. Karabáš, E. Máčajová, R. Nedela and M. Škoviera,
  [Girth, oddness, and colouring defect of snarks](https://arxiv.org/abs/2106.12205),
  [journal version](https://doi.org/10.1016/j.disc.2022.113040).
  We adapt the three Petersen copies and degree-five identifications
  of Theorem 5.1. Their mechanism ensures proper transmission to
  construct snarks. Our two levels of complete graphs and auxiliary
  end pieces provide the deletion and distance properties used
  for large-girth graphs with prescribed black edges.
* N. Ulyanov, [Unrealisable colour sets of cubic 6-poles and
  non-removable hexagons in snarks](https://hexagonmath.org/pdf/2612.00727v1),
  Hexagon preprint, December 2026. Lemma 2.2 counts boundary words
  by Kempe switches on path components. The analogous decomposition
  in our length-14 argument uses components of the full even factor.
  Hexagon's identifier has no implication for the same number on arXiv.
* T. Kasami and N. Tokura, [On the weight structure of Reed-Muller codes](https://doi.org/10.1109/TIT.1970.1054545).
  The elementary support and small-weight bounds for parity conditions
  are classical minimum and second-weight facts. We include proofs.
  Searches for parity extensions of Smith’s theorem to minimum
  two-factors, Kempe classes and prescribed transversal edges located
  Thomason’s parity theorem and related work on connected factors.
  I did not find the same transversal matrix argument or the
  two-circuit lower bound in the results checked.
* [House of Graphs, snarks](https://houseofgraphs.org/meta-directory/snarks)
  supplied the 30-vertex girth-six parent and the weak snark lists
  for the insertion search. Exact records for the examples are
  included in the offline supplement.
* [House of Graphs, connected cubic graphs](https://houseofgraphs.org/Cubic)
  supplied the simple graph inputs. The exact filenames, row counts,
  and input digests are in the two input manifests. The computation is
  exhaustive on the downloaded lists. Catalogue completeness and
  nonisomorphism were not independently proved.

## Later-work check

Queries used English and British spelling, unaccented and hyphenated
author names, both titles, the DOI and PII, and combinations of
“removable edge”, “stability of 4-flow”, “Hoffmann-Ostenhof”,
“Black and White Cycle Conjecture”, “3-edge-coloring conjecture”,
“chord of a bicoloured circuit”, “chord of an even 2-factor”,
“girth”, “Kempe”, “cubic Cayley graph”, “three involutions”, and
“1-factorization”, “AB-factor”, “ear decompositions”, “cyclically
5-edge-connected”, “superposition”, and “multipoles”.
Searches included the open web, arXiv, author
publication pages, OpenAlex citing works and academic search tools.
The September 2026 Black and White Cycle entry was checked separately.
No solution of the full problem, or publication establishing the
same per-circuit bounds through length 13, was identified in these
results. The public indexes can lag, and the complete 2026 article
is a particular gap. The manuscript presents independently checkable
arguments without claiming first publication.
