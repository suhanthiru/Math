# Binary collisions in 3 × 3 matrix multiplication

**Working note, 16 December 2026.** The unrestricted question remains open in this computation. I have neither an identity $T=W+\sum_{i=1}^{20}a_i b_i c_i$ nor a proof that none exists. All the searches and all the ranks below are **over $\mathbb F_2$**. The implication for rational denominators is one way.

## What the computations exclude

In any proposed solution, expand $W$ as three products. Count factors in the resulting 23-term list with multiplicity. A line means the three nonzero points of a two-dimensional linear subspace of $3\times3$ matrices. The following conclusions apply separately in each of the three modes.

- **Every line contains at most four factors in any length-23 decomposition.** The only case that needed a five-product test was slot 478. In a collision, a line containing four must have at least two rank-one points, hence be of type 478 or 480. The three critical four-product tests use slots 481, 482 and 483. At a four-occurrence line all nineteen exterior pairs are [independent in every projection](fourpairs.md), even for a general length-23 expansion. At any line through the center containing exactly three occurrences and fewer than two rank-one points, the [exterior pairs](relations.md) in both projections must be independent.
- **Every row or column space contains at most five factors in a collision.** Six is attainable in an ordinary length-23 decomposition. The [row proof](rows.md) gives respective bounds of three, five and four after projection by the center when its matrix rank modulo that row or column is zero, one or two.
- **The 98 lines of class 484 contain at most two factors**, even in a general length-23 decomposition. This follows from an exact quotient rank of 21. In particular none is a possible direction line of $W$.
- **On class 479, three factors force at most twelve low cosets outside the line** for a collision solution. A low coset contains at least one matrix of rank one. This assertion uses the published list of successful profiles with at least thirteen low cosets. With three factors and at least thirteen low cosets, every length-23 lift repeats the rank-one point and has either sixteen or seventeen low cosets outside, counted with multiplicity.
- **At an invertible center, the 21 projected factors are distinct and between 18 and 20 are low.** Here low refers to cosets modulo the center. A nonzero coset has just two representatives. The proof first reduces to 97 sets of high cosets up to symmetry and then rules out all sets of size at least four by exact completion. With all 21 cosets low, 326 quotient lists survive and none admits the required lift. Among the low cosets no five rank-one representatives can share a fixed left or right factor.
- **Every three-space through the center contains at most five occurrences.** The [plane search](planes.md) and [two final cases](leaves.md) exhaust all seven rank-17 types. Thus at most one of the 21 projected factors may repeat, and a four-occurrence line through the center forces nineteen distinct exterior factors modulo that line.
- **Every four-space contains at most eight factors and every five-space at most eleven.** See the [corner block argument](blockcross.md). The [projected W obstruction](projected.md) gives bounds for the twenty ordinary positions alone. Unless some hyperplane contains eighteen ordinary positions or more, any nineteen ordinary positions contain two disjoint bases.
- **A rank-16 paired span after deleting a row cannot contain an optimum of length 15.** This [row calculation](rowextend.md) tests 565,248 projections at size 18 and 195,766 full lists including inverse moves at size 17.
- **At a rank-two center with all 21 projected factors low, the projected factors must be distinct.** The [repetition search](proofs/twozero-1-4.json) uses the published class-479 profile computation as described below.
- **At a rank-one center there are at least three high factors.** The [missing-point inequality](missing.md) holds over arbitrary fields. At equality the [incidence lemma](incidence.md) rules out at least 148 of 1,469 screened triples in the binary problem. In particular class 479 cannot occur at equality.
- **At most 16 of the 20 ordinary pairs can lie in a single tested paired span.** The [paired-span calculations](spans.md) allow every term to change. They exclude zero, one, two or three exceptions from any of the 64,159 catalogue records in any orientation, including their images under symmetries of the tensor. This result has a catalogue hypothesis.
  
"Center" means one of $a,b,c$ in the displayed definition below. An invertible center is a matrix of rank three, independently of the tensor rank. All obstructions above allow arbitrary other binary factors. The computation at an invertible center does not address a solution with all three centers singular.

### Reproduction

Use Python 3.10 or later with assertions enabled, an optimizing Rust compiler supporting edition 2021, and no Python packages. Start in this folder. The commands below regenerate the covered search trees in fresh subfolders. The full computations can take substantial CPU time.

~~~
python -B replay.py
python -B cert484.py
python -B replay.py --replay --workers 2
python -B cert484.py --replay --workers 2
python -B rowcert.py --ungrouped
python -B sixcert.py --replay
python -B upper488.py
python -B boundcert.py c474 --replay
python -B fourpairs.py
python -B relcert.py --both
python -B h3verify.py
python -B incert.py
python -B pointcert.py rowzero
python -B pointcert.py twozero --start 1
python -B pointcert.py rowthree
python -B planesproof.py --replay
python -B groupcheck.py --replay --cross
python -B leafproof.py --replay --from-table
python -B blockcross.py
python -B projectwc.py --replay
python -B dimensions.py
python -B rowrestore.py --cross
python -B distcert.py dist480 --replay
python -B pointcert.py rowfourb
python -B pointcert.py foura
python -B spanproof.py --replay pairspan span19 span18 star17 plane17
python -B spancheck.py
~~~

The first two commands only audit recorded inputs, block coverage, counts and hashes. The replay commands recompile from source and recompute the searches. The other checks verify upper witnesses, incidence restrictions and independent samples as described in the linked notes. For a shorter independent run use `python -B replay.py --replay c479`. Individual runs use the class names shown by `replay.py`. A partial run assumes any lower bounds on which it depends. Digests detect altered results. They do not on their own prove a negative assertion. The computer proofs here are native exhaustive searches, not Lean-certified derivations.

[Preceding project](../README.md) · [Rank-21 proof for class 484](class484.md) · [Run records](proofs) · [Small upper bounds](quotient_uppers) · [Point-lift test](tangent.py)

## Reduction and assumptions

Use trace order, with matrix unit $e_{ij}$ encoded by bit $3i+j$, indices starting at zero. Products of vectors in this note denote tensor products except when ordinary matrix multiplication is explicitly indicated. Thus
$$
 T=\sum_{i,j,k} e_{ij}\otimes e_{jk}\otimes e_{ki},\qquad
 W=x\otimes b\otimes c+a\otimes y\otimes c+a\otimes b\otimes z .
$$
Transpose only the third factor to convert to output weights. Write $T_U$ for the quotient of $T$ in the first mode by the subspace $U$. Put $R(U)=\operatorname{rank}(T_U)$.

The starting results are the [binary lower-bound paper](https://arxiv.org/html/2610.11823v3), the [December proof](https://arxiv.org/html/2612.19539v1), and [Tomar's Lean repository](https://github.com/tejasvi/rank333-f2). In particular, $R(0)=23$ and $R(\langle p\rangle)\ge21$ for every nonzero $p$. [classes.tsv](classes.tsv) stores numerical input from the [unconditional table](https://github.com/tejasvi/rank333-f2/blob/main/lean/HC/T_K3eD_Cls.lean), with the [packed constants](https://github.com/tejasvi/rank333-f2/blob/main/lean/RT/K3eD_Cls.lean) decoded as explained in [class484.md](class484.md). We use entries 0 through 494 for quotient inequalities. Slot 495 is the ambient space and is handled by the rank theorem. We do not assume the restrictions on first factors specific to a length-22 decomposition.

A length-23 expansion is minimal. Thus every product is nonzero, no point occurs more than twice, and the three pairs $(a,x),(b,y),(c,z)$ are independent. Dependence would make $W$ cost at most two products. The image modulo the center $a$ has length 21, with one surviving distinguished product $\bar{x}\otimes b\otimes c$. The quotient by the entire direction line $\langle a,x\rangle$ has length at most 20.

For any decomposition of $T_U$ of length $r$ and any $S\supseteq U$, the multiplicities of the first factors satisfy
$$
 \sum_{p\in (S/U)\setminus\{0\}}n_p\ \le\ r-\operatorname{lb}(S).
$$
Indeed, all products counted on the left are killed on quotienting further. Every application of a profile enumeration at cost $r$ uses a prior lower bound of $r$, or uses a minimal expansion, so zero products cannot be needed.

## Strengthening the quotient table

| Slots | Prior lower bound | New lower bound | Main evidence |
|---|---:|---:|---|
| 375, 399, 403, 405 | 17 | 18 | [transports.py](transports.py), [six.json](six.json) |
| 452 | 18 | 19 | direct inclusion of dual subspaces |
| 409 | 17 | 19 | inclusion to 18, then exhaustive completion at 18 |
| 210, 240, 241, 363 | 17 | 18 | [small records](proofs/small.json), [triple.rs](triple.rs) |
| 400 | 18 | 19 | exhaustive completion at 18 |
| 467, 468, 474, 477 | 19 | 20 | [467](proofs/c467.json), [468](proofs/c468.json), [474](proofs/c474.json), [477](proofs/c477.json) |
| 484 | 20 | 21 | [separate certificate](certificate484) |

For 210, 240, 241, 399, 403, 405, 468, 474 and 484 the corresponding upper certificates show equality. [uppers.py](uppers.py) applies each list in [quotient_uppers](quotient_uppers) to all 81 ordered pairs of matrix units in the last two modes and tests equality modulo the specified subspace. The other entries in that folder give additional positive controls. No equality above is inferred solely from a failed search.

For five inclusion witnesses the image of the smaller dual basis lies in the larger dual slice space under invertible left and right multiplication and optional transpose. For 375 the sum of all positive point capacities at cost 17 is just 14. [without3.rs](without3.rs) runs a depth-first enumeration with the resulting six improvements at the smaller quotients. It explicitly delegates one profile for each of 210 and 240.

### The two profiles with a triple point

In each delegated profile every one of the fifteen nonzero quotient points occurs once, with two extra copies of the first point $p$. The three paired products at $p$ sum to $BC^\mathsf T$ of rank three. A smaller rank would contradict the prior bound 17. Up to a simultaneous change of the three columns we may fix a basis of the column space of $B$. There are 788,035 such subspaces of $\mathbb F_2^9$, or 5,408 representatives under the inner matrix-multiplication group.

For each invertible slice $M_f$ with $f(p)=1$, the other seven active products imply
$$\operatorname{rank}(M_f+BC^\mathsf T)\le7.$$
The kernel is isomorphic to the fixed space of $C^\mathsf T M_f^{-1}B$. The map from the fixed space is $u\mapsto M_f^{-1}Bu$, with inverse $v\mapsto C^\mathsf T v$. Thus the fixed space contains a plane in $\mathbb F_2^3$. Try all seven planes and impose their linear equations simultaneously on $C^\mathsf T$. There are six such slices for 210 and eight for 240. At a completed partial map, the remaining rank tests and ordinary completion determine whether the fourteen other products can work. The recorded counts for both jobs have zero open branches.

## Enumerating the quotients

[space.rs](space.rs) constructs all left and right invertible actions and their compositions with transpose. It verifies agreement on overlaps and checks the number of subspaces against the Gaussian binomial sum. The action on the dual is of the same form. [general.rs](general.rs) applies the six elementary improvements. Each additional number after a class ID in [replay.py](replay.py) contributes one proved increment to the corresponding bound. Thus an input ending in 409 uses 19 at that slot. The programs only use a promotion after proving it at a smaller quotient.

To enumerate at dimension seven, [plan.rs](plan.rs) first fixes the cosets without a rank-one representative and the low cosets that occur twice. It checks the capacities and keeps one representative of each orbit under the subspace stabilizer. The remaining variables are binary. For the exceptional line 478 the separate generator [line478.rs](line478.rs) handles a low coset of capacity three. The inner group now fixes the choices already made. [mitm.rs](mitm.rs) splits the remaining indices into three blocks. For each partial assignment on the first two blocks it intersects bit sets of last-block choices by size and residual capacity. Surviving assignments are checked against the full retained guards. A partial image larger on the most significant prefix cannot decrease when more bits are set. At a leaf the full stabilizer comparison removes equivalent assignments. Omitting redundant capacity rows can only enlarge the search.

For each profile, [solve.rs](solve.rs) and [complete.rs](complete.rs) implement a dynamic completion check. For each functional $f$ let $M_f$ be the $9\times9$ residual slice and let $u_f$ count unassigned active positions. A necessary condition is $\operatorname{rank} M_f\le u_f$. For a proposed pair $v,w$ at an active position, test $\operatorname{rank}(M_f+v w^\mathsf T)\le u_f-1$.

* At equality $\operatorname{rank} M_f=u_f$, require $v$ in the column space, $w$ in the row space and $w^\mathsf T t=1$ for a solution of $M_f t=v$.
* With one unit of slack, require the column condition or the row condition.
* With two or more units of slack, removing one product cannot yet violate this inequality.

These are exact rank-one update rules. Representatives of $(v,w)$ under the common change of basis $(vG,G^{-1}w)$ of the ordinary $3\times3$ matrices suffice for the first assignment. Subsequent choices use the residual stabilizer. A null residual on every slice at the last step is the full identity. Positive leaves are rechecked. Search cutoffs produce explicit deferred lists. The 107,209,235 profiles in the class-468 search had 1,083 deferrals. They closed negatively after another 7,890,028 nonroot search nodes. [An explicit upper witness](quotient_uppers/468.json) verifies equality at 20. The class-474 run used [row capacities](rows.md) at cost 19. It tested 82,786,440 canonical profiles, with 361 cutoffs closed negatively in a further 8,409,808 nonroot nodes. The [twenty-product list](quotient_uppers/474.json) proves the upper bound. For the three profiles in class 467 requiring a second pass the full node counts are 10,994, 12,238 and 11,467, all negative.

## Five missing products on a line

Five factors on a line would force rank at most 18 for its quotient. The only possible orbit is slot 478, represented by $\{1,2,3\}$. In that case the multiplicities are $2,2,1$ since no point can occur three times. The exterior list of 18 products is minimal. Write its paired matrices as $Q_i$ and its first factors as $u_i$ modulo the line, and suppose the singleton is $p+q$.

Use a functional $f$ with $f(p)=1,f(q)=0$. A completed lift needs a sum of three paired products in
$ T(f)+\sum_i f(u_i)Q_i+\operatorname{span}\{Q_i\} . $
It must have rank exactly three. Lower rank would realize the point quotient by $q$ in at most 20 products. Interchange $p$ and $q$ for the second functional. The two rank-three matrices must share one simple summand, the singleton. For each rank-three matrix exactly 28 simple matrices reduce its rank to two on subtraction. In its three-dimensional column and row spaces, there are seven nonzero first choices and four dual choices pairing to one.

[The profile computation](proofs/c478.json) has 107 buckets and 28,951 canonical profiles. All 36 cutoffs lie in buckets where the extra coset represented by 4 occurs three times, certified by [status478.rs](status478.rs). This would give eight products in the top row, contradicting even the first, purely dimensional, row bound of seven in [rows.md](rows.md). There are 21,886 profiles outside those buckets. No deferred case can yield a lift.

Of the profiles completed in the original pass, 32 admit solutions, producing 1,793 projected lists. [The Gray walk](lift5.rs) gives 176,910 rank-three candidates and no common summand. Independently, [the kernel test](lift5.py) takes the 197 lists left by the elementary row bound. Every rank-three matrix has a kernel plane in a fixed five-dimensional probe. Solving for all 155 planes and checking the resulting ranks gives 19,577 candidates and no common summand. Both algorithms try all three choices of singleton.

## The four missing products

Suppose four of the 23 first factors lie in a line $L$ of rank bound 19. Its quotient has a minimal length-19 decomposition with nonzero first factors. For fixed representatives $u_i$ write $Q_i=v_iw_i^\mathsf T$. For $f$ nonzero on $L$ form the affine family
$$
 V_f = T(f)+\sum_i f(u_i)Q_i+\operatorname{span}\{Q_i\}.
$$
Changing $u_i$ by elements of $L$ realizes the coefficients freely. For two independent restrictions to $L$ the two families of changes are independent.

Some point $p$ in $L$ appears twice. None can appear three times by the point rank bound. Choose $q$ independent of $p$. The other two first factors are $q+\beta p$ and $q+\gamma p$ for unknown bits. For $f(q)=1,f(p)=0$, the missing matrix in $V_f$ is a sum $D+E$ of two simple matrices. It must have rank two, since rank at most one would give a decomposition of the point quotient by $p$ of length at most 20. Each binary rank-two matrix admits exactly three unordered two-product splittings, corresponding to bases of its two-dimensional row space up to exchange. For $g(p)=1,g(q)=0$, choose $\beta,\gamma$ and search for rank two in $V_g+\beta D+\gamma E$. A lower rank would combine the two $p$ products and contradict minimality. Split the resulting rank-two matrix in all three ways, restore the representatives and compare the full tensor.

| Class | Profiles checked | Profiles admitting completion | Projected lists | Full lifts before deduplication | Distinct lists |
|---|---:|---:|---:|---:|---:|
| 481 | 1,767,796 | 12 | 1,053 | 8,943 | 8,943 |
| 482 | 230,270 | 1 | 162 | 1,212 | 1,212 |
| 483 | 2,251,132 | 34 | 316 | 3,885 | 2,058 |

[allsol.rs](allsol.rs) exhausts all pair completions of the successful profiles. [lift4.rs](lift4.rs) walks the affine family in Gray order. [crosslift.py](crosslift.py) independently fixes a probe of dimension four. The kernel of every rank-at-most-two matrix meets that probe in dimension at least two. For all 35 planes in the probe the script solves the associated binary linear equations and verifies each candidate's actual rank. It also checks all 729 coefficients of each lift in output order. The table counts lists modulo permutation, after normalizing the projection search. These are not counts of all orbits of the full tensor.

Every $W$ expansion contains a triple with two equal factors in one mode, where the other two modes have complementary repeated factors. The check also detects changes of basis on the repeated pair. If that pair contributes $b c^\mathsf T+d e^\mathsf T$, the third product can use the crossed pairs $(b,e),(d,c)$ or $(b+d,c+e)$. Two independent checkers found no such triple in any lift. The nine first-pass cutoffs in 481 closed negatively on a longer second pass. Since the other line classes except 478 and 480 already have rank bound at least 20, all lines with fewer than two rank-one points now have capacity at most three in a collision. [geo.py](geo.py) constructs all 43,435 lines and their types.

## Three missing products on a class-479 line

For $L=\langle 1,10\rangle$ use [Tomar, §5](https://arxiv.org/html/2610.11823v3), including its **additional assumption of at least thirteen low cosets among the twenty projected factors**. The large prior computation is an external input. [input479.json](input479.json) records the ten successful labels from the [run summary](https://github.com/tejasvi/rank333-f2/blob/main/data/run/run_summary.json) and the [ordered coset representatives](https://github.com/tejasvi/rank333-f2/blob/main/lean/E1G/IP_l479cw.lean). Decode the packed labels in seven-bit fields and the representatives in nine-bit fields, least significant first. [rootonly.rs](rootonly.rs) recomputes every completion from the first factors. Restricting the symmetry choice to the first paired product gives 36 ordered leaves for nine profiles and 216 for the tenth, matching the reported 540. Removing permutations at equal first factors gives 216 lists.

With three products in the line we have two cases.

* For first factors $p,p,q$, use independent rank-two and rank-one affine fibers and split the rank-two matrix in all ways.
* For $p,q,p+q$ each of the three nonzero restrictions yields a matrix of rank at most two. None can be zero by the point bound. Two cannot have rank one, since two independent such slices would give a length-22 decomposition. Thus some two have rank two. Split both, using every possible choice of common rank-one summand, and repeat with all three choices of the two slices.

The [Python probe search](lift3.py) and [Rust Gray enumeration](lift3.rs) recover the same bytes for the sorted 270 full lists. All have two copies of the rank-one point and one of the rank-two points. There are 90 lists at sixteen low cosets and 180 at seventeen. None contains $W$. The entire class-479 conclusion assumes the published numerical exhaustiveness of the ten profiles, which is more specific than the published theorem excluding two-term lifts. The replay repeats the completion and three-product lift stages from those ten inputs.

### A line with two rank-one matrices

At a type-480 line through the center containing four occurrences, all nineteen exterior first factors are distinct modulo the line by the [plane theorem](planes.md). At least one must be high modulo the line. Indeed [distinct.rs](distinct.rs) tests all subsets of nineteen among the 35 low points subject to the quotient and row capacities and symmetry reduction. At zero high points there are 1,146,185 representative profiles and 22,265,166 completion nodes. The second pass on 78 deferred profiles took 733,259 more nodes. None gave a quotient list. This result uses [its own replay](proofs/dist480.json).

## Low factors at a rank-two center

Normalize the center to $17=e_{00}+e_{11}$. Of the 255 nonzero quotient points, 46 have a rank-one representative. A repeated point must give a four-occurrence line. The only possibility is type 480, with three such points. For at most seven high factors the type-479 result above excludes three other low points. Indeed a third occurrence on such a line would leave at least thirteen low factors outside it, each still low in the line quotient.

In the all-low case [sing.rs](sing.rs) enumerates subsets of the three possible doubles up to the stabilizer of $17$. The remaining variables are single occurrences. It imposes the row capacities of five or four according to the rank of the projection of the center, as well as the other quotient inequalities. With at least one double, 14,293,055 representative profiles survived these constraints. There were no solutions and the 70 first-pass cutoffs were all decided after 5,419,054 further nodes. The result uses the external type-479 list assumption.

## Projection at an invertible center

Move $a$ to the identity matrix $I$ by invertible left and right multiplication. If two projected factors agree then their preimages, together with the two copies of $I$, put four products in a line containing $I$. The saturation results therefore force distinctness.

Among the 255 nonzero quotient cosets, 49 contain a rank-one matrix. Such a representative is unique, as the sum of two rank-one matrices cannot be $I$. The capacity inequalities leave only 108 possible high cosets, 84 of line class 488 and 24 of class 491. The stabilizer acts by conjugation and optional transpose, giving 336 transformations.

Two different computations enumerate the possible high subsets. [marked.rs](marked.rs) works on all the flats of the quotient. [shadow.rs](shadow.rs) successively quotients by the members of every subset, using fresh coordinate transports, and checks the rank bound for that span. Both give the following distribution.

| High cosets | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Before symmetry | 1 | 108 | 1,932 | 6,860 | 5,586 | 2,100 | 672 | 168 | 21 |
| After symmetry | 1 | 2 | 13 | 32 | 30 | 11 | 6 | 1 | 1 |

The distribution gives necessary conditions. It does not assert that every set extends to a profile. The [completion program](wrun.rs) adjoins exactly the required number of low cosets. [wide.rs](wide.rs) tests all 256 dual vectors in two banks. Before the full pair test, it projects each necessary pair set to the ordinary matrix product $bc$ and intersects those images. An empty intersection suffices for rejection. The inner symmetry preserves $bc$.

| High count | Canonical profiles exhausted | Quotient solutions |
|---|---:|---:|
| 8 | 93 | 0 |
| 7 | 3,477 | 0 |
| 6 | 87,269 | 0 |
| 5 | 2,924,635 | 0 |
| 4 | 76,184,739 | 0 |
| 3, all class 488 | 210,153,972 | 0 |
| 0 | 46,626,814 | 326 |

For high counts five through eight the replay keys are [sixplus](proofs/sixplus.json), [fiveA](proofs/fiveA.json) and [fiveB](proofs/fiveB.json). At count four the two records are [rowfourb](proofs/rowfourb.json) for seeds 48 through 64 and [foura](proofs/foura.json) for 65 through 77. The former uses the row restrictions too. There were no deferrals at counts four through eight. At three, [rowthree](proofs/rowthree.json) checks seeds 16 through 29, with 79,365 additional nodes on two deferred profiles. This row excludes only triples from class 488. At zero, [rowzero](proofs/rowzero.json) closed the 55 deferred profiles with a further 7,971,622 nonroot nodes. All 326 quotient solutions at that count failed the final direction test below, checked both by Rust and by Python. The [positive controls](points.py) come from actual length-23 decompositions with a repeated factor of each matrix rank. Run the compiled [wtest.rs](wtest.rs) with a single argument 1, 17 or 273. Other arguments perform sampling only.

### Exact test of the final direction

Let $s=(\bar u_i,v_i,w_i)_{i=1}^{21}$ be a quotient solution modulo $a$. Choose any $f$ with $f(a)=1$. For a distinguished index $j$, the necessary and sufficient condition to restore $W$ with transverse product $u_jv_jw_j$ is
$$
 T(f)+\sum_i f(u_i)Q_i\ \in\
 \operatorname{span}\{Q_1,\ldots,Q_{21}\}
 + v_j\otimes C + B\otimes w_j .
$$
Here $B,C$ are the whole nine-dimensional second and third spaces. The first summand on the right chooses the lifts of every first factor by adding a multiple of $a$. The two other summands are exactly the two missing central products. Conversely a solution of this linear system specifies all 23 products, and their contractions agree on $a^\perp$ and on $f$. Independence follows from binary minimality. [tangent.py](tangent.py) solves the equations, verifies direct tensor entries and, on a hit, calls the first 2-adic lift test at depths one and at least two. Its self-test compares this criterion against projecting the paired matrices modulo the two central factors.

## Scope for rational algorithms

For an algorithm of length at most 22 over $\mathbb Q$ or $\mathbb Q_2$ with exactly two nonintegral tensor summands at 2, the two negative minimum entry valuations must coincide. Normalize the two primitive pure tensors using a common unit position. They agree up to sign modulo $2^d$ at depth $d$. Their divided difference gives the binary $W$ above. The other twenty summands must survive since otherwise one gets at most 22 binary products. See [the parent note](../note.tex) for the reduction. These tests impose additional necessary conditions in that denominator pattern. They do not rule out every such pair of poles, do not settle rational tensor rank, and do not bound complex tensor rank by reduction modulo two.

