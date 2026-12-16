# Erdős 617 research log

## 2026-12-15

The goal is to prove the conjecture for all integers r at least 3, or exhibit a verified counterexample. No claim of a complete solution at this stage.

The [cutoff ledger](https://teorth.github.io/optimizationproblems/constants/101a.html) lists claims through 12 and from 9,825 upward as of the last search, with verification qualifications. The [five-color paper](https://arxiv.org/abs/2610.24484) supersedes the initial project assumption that five is open. I checked the arguments in [Larmer's pivot note](https://github.com/jacklarmer/erdos-617/blob/main/eight.md) and the opening of [his cutoff draft](https://github.com/jacklarmer/erdos-617/blob/main/cutoff8.md), and consulted [Sneiderman's core note](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff/proof/overfull-core.md), [order twelve](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff/proof/order-twelve.md) and [December cutoff argument](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff-13500/Argument.md). I have not replayed their Lean proofs.

### A minimal subgraph with a fixed budget

Assume every color has independence number at most r. Fix a least-used color. Write B(r) = r(r-1)/2. Take the smallest k for which a (kr+1)-vertex induced subgraph H satisfies

    alpha(H) <= k,    e(H) <= k B(r) + r(r+1)/2.

The global average guarantees k exists. No monochromatic (r+1)-set exists, so k >= 2.

If the minimum degree s-1 is below r, delete the closed neighborhood of a minimum degree vertex. This costs at least B(s) edges by the degree sum on the deleted set and leaves independence at most k-1. Delete r-s further vertices of current maximum degree. Each such vertex has degree at least r by the independent-set bound n/(1+average degree) since there are more than (k-1)r vertices. This costs at least B(r) altogether and contradicts minimality. Hence the minimum degree is at least r.

Now deleting ANY (k-j)r vertices costs at least (k-j)r²/2 by summing degrees and dividing by two. Thus for 1 <= j < k, every jr+1 vertices of H contain j+1 independent vertices. In particular each nonempty independent set of size t in H has closed neighborhood of size at least tr+1, by applying this result to the nonneighbors when t < k, and by maximality when t = k.

If k = r, H is r-regular by the budget. Brooks' theorem gives an r-coloring (no clique of size r+1 and r >= 3), impossible by the order. So k < r. A clique Q of size r in H is also impossible. H-Q has an independent k-set, and each of its vertices has at most one neighbor in Q, since its edges to Q must show every other color. Extend by an unused vertex of Q.

The minimality refers to the edge budget as well as the independence bound. Using only the smallest overfull set by order would risk losing the global budget. These observations let us use the local neighborhood counts without needing to normalize colors or to prove isolation of lines.

### Additional draft results

* [Packing bound](packing.md). For clique number at most $g+1$, $g\ge3$, the short deletion argument bounds the number of disjoint maximum cliques required by the edge budget. This supplies disjoint sets of pivots even in subgraphs whose independence bound is smaller than $r$.
* [Full-line bound](full-lines.md). For $g=r-1$ a different potential uses the coloring hypothesis. It gives at least $r-(g^2-g+5)/(2g-3)$ disjoint full cliques in a sparsest color and $k\le(g^2-g+5)/(2g-3)$ in the minimal graph. This is strictly below $r/2$ for $r\ge15$. Combining with the local theorem leaves $\sqrt{r/6}<k<r/2$.
* [Local theorem](local.md). If $r\ge6k^2$, then in a balanced coloring every $kr$-vertex set with independence at most $k$ in the selected color partitions into $k$ cliques of size $r$. Thus the obstruction of order $kr+1$ is impossible throughout this range. This result does not use any externally reported cutoff theorem.
* [Finite proof](finite-proof.md) and [integer check](verify.py). The current argument excludes $3\le r\le19$ in a single framework. The run uses 77 more detailed neighborhood cases beyond the initial edge tests, counting auxiliary bounds as well. It uses no input data or third-party software. See [the two-pivot improvement](two-pivot.md) and [the nineteen-color tests](nineteen.md). Several exploratory variants are in the development directory. A computational check of the integer inequalities cannot certify the graph deductions.
* [One unrestricted row](one-row.md), [two unrestricted rows](two-rows.md), and [robust local result](robust.md). These use the fact that missing pairs within one enlarged row force contacts in another. The robust result excludes independence number at most $h$ on $hr+z$ vertices even with up to $(r-1)z/4$ extra edges, when $r\ge20h^2$ and $1\le z\le r$. This allows a reduction using pairs to control independent sets of more than two vertices.

* [Removing full rows](peeling.md), [random completion](completion.md), and [a partition inequality](partition.md). These steps apply to unbounded parameters. They use and develop ideas from [the 9,825 cutoff argument](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/cutoff-9825/Argument.md).

When a few pivot cliques are much smaller than $r$, their assigned visitors can have many missing pairs. A useful constraint is that all visitors on a given pair of pivots compete for the same edges between those cliques. The ranked bounds in Section 5 of the finite argument account for this effect. Another is the independent-set inequality (3) there. For the full problem the current methods still permit many such configurations. Survival of a parameter profile says nothing about realizability by an actual coloring.

### A first uniform bound

* [Two largest deficits](pair.md) and [rational certificate](pair.py). Their sum exceeds $0.235$ after normalizing by $r$, for $r\ge1000$.
* [Weighted arrivals](arrival.md) and [box certificate](arrivals.py). A criterion for a graph with the missing-pair bounds to split into cliques improves the local condition to $r\ge5h(h-1)$ and allows some edges to have been added.
* [Uniform proof](cutoff.md) and [integer certificate](cutoff.py). The first version covers $r\ge6000$, using [the partition estimate](partition.md), [the auxiliary graph](completion.md), and adaptive moves when completing the independent set.

### Improved uniform argument

* [Two large deficits from contact counts](contacts.md) and [certificate](contacts.py). Counting the demands of missing pairs at their other supports gives $d_1+d_2>0.30$ when $r\ge500$.
* [Deletion estimate](deletion.md) and [certificate](deletion.py). An induction for the minimum internal missing-pair count when the graph has few excess edges and every cheap partition has large rows.
* [Improved uniform bound](uniform.md) and [certificate](uniform.py) for $r\ge3000$. The argument accounts for tight subsets in the fractional assignment and uses nonuniform sampling probabilities.

* [Twenty colors](twenty.md) and its [integer check](verify20.py), with [the final matching cases](adaptive.md). The run tested 17 sets of order and minimum-degree parameters. The last matching arguments were applied 12 times, with counts 1, 1, 6, 4 for cases 5A, 5B, 6A, 6B respectively.
* [Short-list argument](focused.md) and [certificate](focused.py) for $r\ge1500$. A second sampling probability bounds the cost of the partition after deleting the auxiliary edges. The final accounting works on a decreasing set of unpaid vertices and retains some weight for the shortest list. The check covered 630 parameter cases and 283,177 intervals of possible leftover mass.

* [Degree and replacement bounds](replacement.md), with the [21- and 22-color arguments](twenty-two.md) and [exact test](verify22.py). For 21 colors the check excluded 20 parameter sets with 304 traces. For 22 colors it excluded 21 parameter sets with 2,834 traces.
* [Stronger deletion estimate](sharper.md) and [certificate](sharper.py) with 37 additional bounds, checked over 17,760 boxes.
* [Linear rule for heavy rows](linear.md) and [certificate](linear.py) for $r\ge1000$. The run passed 631 cases, 440,726 intervals for the deviation, 71,272 extension tests of each type, and 14,755 protected-list tests. The smallest certified final product margin was at least $122324/600000000000$.

These are research drafts. The combined range so far is $3\le r\le22$ and $r\ge1000$. Orders 23 through 999 remain outside these arguments. The arithmetic certificates are separate from the combinatorial proofs and cannot certify them.

## 2026-12-16

The references above describe the starting point. During this work I also located [Uyar's cutoff note](https://aliuyar.dev/math/erdos-617-balanced-colouring-cutoff-3200/), [Tilley's deposit](https://doi.org/10.5281/zenodo.25251931) and [Sneiderman's proposed improvement](https://github.com/teorth/optimizationproblems/pull/921). The literature and discussion are moving quickly. The figures in this workspace describe the scope of the arguments here. They make no claim of priority or external acceptance.

### Arithmetic and proof notes

* The [23- and 24-color argument](twenty-four.md) uses [opposite assignments](oriented.md), [near-minimum packing](near-packing.md), the [four-list estimate at ten](ten.md) and [verify24.py](verify24.py). Both orders passed 25 parameter sets. The numbers of traces were 44,339 and 292,635.
* The [25-color argument](twenty-five.md) uses the [missed-color bound](skipped.md), [labels on missing pairs](stars.md) and [verify25.py](verify25.py). The packaged checker reproduced the development run, accounting for 4,555,122 traces across 29 parameter sets. There were 34 uses of the two-partner argument. The alternative method in [hall.md](hall.md) also eliminates these 34 traces, using only the simple version of its last test.
* At 26 colors the [finite count](finite-counts.md) uses [the bounded-load replacement argument](hall.md) including the cubic estimate. The run of [verify_finite.py](verify_finite.py) with [finite_rows.rs](finite_rows.rs) passed all 30 parameter sets with trace counts `2060366, 439925, 335065, 129908, 0`.
* At 27 colors the [finite count](finite-counts.md) used [clique degree bounds](clique-degrees.md) and [additional assignment and matching bounds](finite-extra.md). A combined rerun of 27, 26 and 25 passed 34, 30 and 29 parameter sets respectively. At 27 the last test ruled out five choices left from 8,153,271 row choices.
* At 28 colors [variable matching](variable-matching.md) permits trading more deleted points for fewer filled pairs. The compiled row checker passed all 35 parameter sets, visiting 63,041,355 row choices. The pivot and trace totals appear in [the finite count](finite-counts.md).
* For the uniform argument, [the ranked bound](ranked.md) and [ranked.py](ranked.py) give a lower bound of $0.36$ for the sum of the two largest normalized deficits. The [joint argument](joint.md) and [joint.py](joint.py) lead to a proposed cutoff of 600. The [strengthened bound](pressure.md) and [pressure.py](pressure.py) bring this to 500. The latter calculation passed all ten values of $h$ with 18,923 recursive box checks. The smallest recorded scoring margin was at least $1438/600000000000$.
* The [incidence estimates](projection.md), [neighborhood reformulation](common.md) and [alternative credit argument](credits.md) concern separate routes toward a proof. The cutoff of 500 does not rely on them.

The calculations check integer or rational implications conditional on the combinatorial proofs. They have no way of independently certifying the translation from graphs to those implications.
