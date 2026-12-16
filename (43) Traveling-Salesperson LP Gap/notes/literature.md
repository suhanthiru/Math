# Scope of the 4/3 question and the computational baseline

Literature and release check, 15 December 2026. The comparisons below distinguish published results from claims in preprints and archives. They do not constitute an independent verification of every cited theorem.

## Exact target

For $n\ge3$ and nonnegative symmetric metric $c$ let $C$ be the cost of an optimal Hamiltonian cycle. Write $L$ for the minimum of $cx$ subject to $x\ge0$, $x(\delta(v))=2$ and $x(\delta(S))\ge2$ for every nonempty proper $S$. The upper bound is $C\le4L/3$ for every such metric. Equivalently $C\le4cx/3$ for **every** feasible point and metric. It suffices to prove this at extreme points. A strict example $3C>4cx$ for any feasible $x$ suffices to disprove it. A matching rational LP dual also certifies the value of $L$ in an example. Maximizing $C/(cx)$ over metrics at fixed $x$ can include instances with $cx>L$. Those ratios are lower bounds on the instance gap, and the maximum over all vertices is the unrestricted gap at this order. Nonzero pseudometrics give the same supremum, by adding a constant off the diagonal. The usual lower bound is a limit. The data here give no evidence of equality at any finite unrestricted order.

## Order by order

[Cook, Hougardy and Petrich, v5, 8 September 2026](https://arxiv.org/abs/2603.12995), Table 4, and their [Bonndata release 3.0](https://bonndata.uni-bonn.de/dataset.xhtml?persistentId=doi%3A10.60507%2FFK2%2FJK95PC&version=3.0) use one representative of each **weighted** isomorphism class, including the tour. The supplied DOI ending in QJK95PC did not resolve. The repository and paper give [10.60507/FK2/JK95PC](https://doi.org/10.60507/FK2/JK95PC). Release 3.0, CC BY 4.0, is dated September 8. The metadata are in refs/bonndata.json. The authors' unmodified README in data/README.txt describes both encodings. The main and half lists through order 13 were consumed locally, with checksums in notes/bonn-files.log. Larger orders in this table are the authors' results.

| Order | All extreme points | Half-integral extreme points | General maximum | Maximum on half-integral extreme points |
|---:|---:|---:|---:|---:|
|3–5|1 each|1 each|1|1|
|6|2|2|10/9|10/9|
|7|3|3|9/8|9/8|
|8|13|12|8/7|8/7|
|9|56|42|7/6|7/6|
|10|462|208|20/17|20/17|
|11|4,973|1,023|19/16|19/16|
|12|68,342|5,638|6/5|6/5|
|13|1,050,837|31,692|35/29|35/29|
|14|17,672,908|185,644|17/14|17/14|
|15|319,185,400|1,109,906|11/9|11/9|
|16|6,165,914,700|6,780,557|27/22|27/22|
|17|—|42,134,667|—|53/43|
|18|—|266,146,869|—|26/21|

Here a dash means that a full enumeration and matching gap certificate are absent from this baseline. An order-17 or order-18 optimum with a listed half-integral extreme optimum is covered. The enumeration alone does not address every nonextreme half-integral optimum, since a face need not have a half-integral vertex just because it contains a half-integral point. In particular, approaching $4/3$ from below does not refute the conjecture. The unrestricted orders to investigate for a violation start at 17. The first half-integral extreme order beyond these tables is 19.

Benoit and Boyd treated general orders through 10. The later general catalogue through 12 missed one class at 11 and 22 at 12. At 13 and 14 the old half-integral counts missed 5 and 18 respectively. A previous Bonndata half-integral order-17 file missed four. Use v3.0. Cook et al. use biconnected supports, vertex generation on constrained faces, and a separate search for worst metrics. They report independent vertex-enumerator checks with lrs through 14 and Normaliz through 15. The difference between that work and a fixed-excess theorem is essential. The latter allows arbitrarily long degree-two paths.

## Results allowing unbounded order

Write $k=|\operatorname{supp}x|-n$. Ranges below are inclusive.

* [Villa, Vercesi, Barta and Mastrolilli, IPCO 2026, arXiv v3](https://arxiv.org/abs/2507.07003) treat $k\le6$. Their **separate** [August Optimization Online preprint](https://optimization-online.org/wp-content/uploads/2026/08/n_plus_8.pdf) treats $k\le8$, correcting 715 to 716 and giving counts $1,5,44,716,19386,701749$ at excesses 3 through 8. The revision date of the IPCO arXiv file is later than the separate preprint. Using only the arXiv title would give an obsolete boundary. Their bound concerns a sparse optimum. Their ancestor method and the monotonicity under extending unit paths are direct precursors.
* [Husain Naser, SSRN](https://doi.org/10.2139/ssrn.7395957) and [the archived calculation](https://zenodo.org/records/21870868) also report $k\le8$. The [post-freeze report](https://github.com/HusainNaser/tsp-slice-first-enumeration/blob/main/results/reports/dependency_free_verification_postfreeze_20260806.json) counts 735,627 current certificates in the excess-eight calculation. Its counts for orders 11–15 agree with our orbit numbers and its 148,725 at order 16 agree with our number of distinct weightings before taking the 114,847 orbits. Those conventions account exactly for the difference from 701,749. This statement compares counts and does not assert a bijection with Naser's archive. The [separate n+7 repository](https://github.com/GiladR1979/metric-tsp-nplus7-certificates) describes its own catalogue assumptions.
* [Barta, Mastrolilli, Vercesi and Villa, An Asymptotic Framework, August 2026](https://optimization-online.org/wp-content/uploads/2026/08/AF.pdf), Theorems 3.3, 4.7, 4.9 and Section 5, identify the limit for growing unit paths using compulsory walks, prove $4/3$ for fractional-negligible points and construct broad limiting families. The mandatory formulation in this project belongs to that line of work. The finite-length interpolation, the obstruction without a three-unit cut, and the new ranges require additional arguments. In particular a cut of exactly three unit edges forces some one of them doubled and gives a limiting lower bound of $4/3$. It does not alone prove an upper bound.
* [ChiaoWei Wang, Fixed-Terminal Paths and Finite Certificates, Zenodo, November 2026](https://doi.org/10.5281/zenodo.24630526) proves an equivalence with $2P+C\le4L_{st}$ where $P$ is the cheapest prescribed-endpoint Hamiltonian path, $C$ the cheapest closed tour, and $L_{st}$ the path LP. Theorems 4.2 and 5.1 give the marked-core criterion and the partition condition for connecting an odd-set law. Theorem 6.3 treats all terminal choices through order 13, and all orders with some optimal standard path solution supported on at most $n+6$ edges. After adding the unit mark this means closed excess at most 7. Theorem 7.7 gives three equal-weight walks for every closed half-integral point with $k\le11$. In particular the partition criterion and the generic marked reduction are prior work. The manuscript also gives a unit split at a unit endpoint, a tight triangle expansion and reductions concerning cubic graphs. We use the narrower attribution of these specific results.
* [Matteo Fischetti, v3](https://doi.org/10.5281/zenodo.24971816), indexed by [aiXiv](https://aixiv.online/abs/2612.03109), reports nine equal-weight walks for third-integral points with $k\le6$ (508 cores) and three for half-integral points with $k\le10$ (2,985 cores), including nonvertices. These are preprint claims. The number of walks is a stronger requirement than the existence of a distribution with the right average. The nine-walk theorem here for $3x$ integral has a different hypothesis, a full binary hierarchy with no excess limit. The twelve-walk theorem treats that hierarchy with $4x$ integral.
* The classical half-integral cycle-cut theorem and its algorithmic variants are detailed below. Tight triangle, square and related fractional 2-matching classes in the earlier literature also give special-case bounds. We make no priority claim for intersections with these classes.

These comparisons motivate testing the complete excess-nine core range, orders 12–18, without requiring a full order-17 census. Another independent direction is to permit large trees of small pieces or other specified pieces. Neither the number of vertices of the complete graph nor the excess is then bounded. The universal inequality and its restriction to arbitrary half-integral extreme points remain unresolved by the cited results.

## Why the algorithm and LP questions differ

The approximation ratio of an algorithm against the **optimal tour** bounds $\mathbb E[\mathrm{ALG}]/C$. A guarantee $\mathbb E[\mathrm{ALG}]\le\alpha L$ implies both $C/L\le\alpha$ and the algorithm guarantee. The converse implication fails. A lower bound on one algorithm's output leaves the optimal tour unconstrained except for the comparison actually proved.

* [Karlin, Klein and Oveis Gharan, approximation algorithm, v6](https://arxiv.org/abs/2007.01409) and [their LP-relative result, v3](https://arxiv.org/abs/2105.10043) are distinct. The latter gives a saving exceeding $10^{-36}$ over $3/2$ against $L$. [Zhao Song's September preprint](https://arxiv.org/abs/2609.34600) describes the intermediate Gurvits–Klein–Leake improvement and claims an LP-relative saving greater than $2.78621\,10^{-18}$. We use neither numerical improvement in the proofs.
* For a supplied half-integral optimal $x$, [Klein and Taziki, Theorem 1](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.21) bound the expected cost by $1.49776\,cx$. This is an LP bound. It covers more points than a cycle-cut hypothesis.
* [Jin, Klein and Williamson, v2](https://arxiv.org/abs/2211.04639), Theorem 1, establish expected cost at most $4cx/3$ by a specific distribution on the half-integral cycle-cut class. They recursively extend the law at the four ports of a tight shore. Their result is already sharp on this class in the limit. The condition is that each nonsingleton tight set can be partitioned into two nonempty tight sets.
* [Jin, Klein and Williamson, v2, 3 July 2026](https://arxiv.org/abs/2607.01536), [Operations Research Letters](https://doi.org/10.1016/j.orl.2026.107493), Theorem 1.2, instead bound the cost of a maximum-entropy 1-tree of marginals $x$ plus a cheapest perfect matching of the odd vertices, for any root, by $10cx/7$ in expectation. See Lemmas 3.2–3.4. The local stationary extension maintains connectivity, has probability $3/28$ of a double per labelled half edge and expected load $5/7$. The matching cannot cost more than their sampled correction. This proves an algorithm-specific LP bound that is weaker than $4/3$ on the same class.
* [The maximum-entropy lower bound, v2](https://arxiv.org/abs/2311.01950), Theorem 1, is $11/8-o(1)$ against $C$ on graphic instances for the studied algorithm. In particular this algorithmic obstruction is compatible with a $4/3$ integrality gap.
* [Gupta, Sohrabi and Tunçel, v2, 3 December 2026](https://arxiv.org/abs/2611.13585) give $89/64$ against the subtour relaxation for graphic TSP. [The 14 December Hexagon preprint](https://hexagonmath.org/2612.01946v1) claims an approximation below $4/3$ against the optimal graphic tour. Neither yields the unrestricted LP claim. The Hexagon identifier is local to that site.

The proofs and data in this project do not rely on the validity of newer preprint claims. They use standard results such as finite LP duality, Edmonds' matching theorem and the spanning tree packing criterion where stated.
