# Exchange reductions for four agents and ten goods

See [the full note](ten_goods.tex) for the theorem, the alternative verified reduction and the applications. This overview treats all rankings together. Results here use the conservation of actual goods. A source means an agent with **no incoming** strict envy edge. The comparison is always EFX₀.

## Setup and provenance

The method of lexicographically maximizing over **all partial** EFX allocations, as well as the earlier two-nonsingleton escape, follows [J. Bratby's excess-four manuscript, sections 4–5 and appendix A](https://github.com/jb11206/EFX_four-more-goods-than-agents/blob/b1fc0737e66fdfd7d786b3e364358065dec322f4/proof/EFX_EXCESS_FOUR_MANUSCRIPT.tex). The manuscript credits Mahara for the exchange behind that escape. The counting and substitutions below address the different inventory of ten goods.

If a counterexample exists, it has one with positive values and distinct sums for distinct subsets in each row. Each of the finitely many complete allocations has a strict failure, which persists on a neighborhood. Intersect those neighborhoods, make the entries positive, and avoid the finitely many nontrivial equality hyperplanes. Work in this generic setting until the end.

Fix a priority order of the four agents. Choose a partial EFX allocation X with lexicographically largest utility vector in that order. Write F for the nonempty pool, k for its size, and uᵢ for vᵢ(Xᵢ). A partial competitor may discard previously allocated goods. A complete allocation need only be EFX.

Call a set safe if every one-good deletion is valued at most uᵢ by every i. Old bundles are safe. If bundles are disjoint and safe and each recipient stays at least at the old floor, the allocation is EFX. A preferred set is one that some agent values strictly above its old floor. A minimum-cardinality preferred subset of any set is safe, whenever such a subset exists.

* Nobody prefers F. Otherwise give a minimum preferred subset of F to a preferring agent, releasing its old bundle. This contradicts maximality. In particular all bundles are nonempty.
* Each singleton taken from a nonsingleton old bundle is worth at most uᵢ to every observer i. The same holds for a free good. Every pair formed from these items is therefore safe.
* Write i → j when i envies j. An old directed cycle would give a strict improvement by rotating its bundles. Thus the old graph is acyclic.
* For a source j and f in F, choose a minimum-cardinality preferred subset P of Xⱼ ∪ {f}. The whole set is preferred by j by positivity. No preferred subset can omit f, since j is a source. No preferred subset can be just {f}. The chosen set cannot be preferred by j, since directly replacing Xⱼ by P would improve j, keeping every other floor unchanged. In particular P cannot be the whole set. Thus P = Rⱼ ∪ {f} with Rⱼ a nonempty proper subset of Xⱼ. Call an agent preferring P a claimant. We draw a labelled edge from the claimant to j. In j's own row the unused complement Qⱼ = Xⱼ \ Rⱼ is worth **strictly more** than f, by additivity and genericity. For any specified claimant we may use its favorite |Rⱼ| old items of Xⱼ, since the cardinality is unchanged and preference persists. No source owns a singleton.
* At a vertex j that is not a source, we may instead select an ordinary incoming envy edge, using the whole old Xⱼ. A simple directed cycle with distinct labels on its labelled edges is impossible. Give each tail the whole old bundle or the indicated preferred subset at its head. These parcels are safe, strictly improving and disjoint, with all vertices outside the cycle unchanged. The same proof excludes a labelled edge whose tail is reachable from its head by old edges.
* There are at least k+1 sources. Otherwise pick distinct free items for the sources and one incoming edge of the indicated kind at each vertex. Following predecessors yields a forbidden cycle. This gives 10 ≥ 4 + (k+1) + k and hence k ≤ 2.

## Substituting a leftover

In a cycle that reuses the same free good, let i be a source on the cycle and let its successor j also be a source. If Qᵢ and Rⱼ are both singletons, i can take Qᵢ ∪ Rⱼ instead of {f} ∪ Rⱼ. This is a safe pair and strictly improves i. Here Qᵢ must be worth at least the offered f to i. This holds when the two labels coincide. It also holds for **either** free item if Xᵢ is a pair. Indeed, for any nonsingleton owner i and old good h in Xᵢ, the safe pair {h,f} cannot improve i. Therefore vᵢ(Xᵢ \ {h}) > vᵢ(f). Each substitution uses its own unconsumed item. It interferes with no other parcel.

## Theorem. Two free goods are impossible

This part needs only Pareto maximality among partial EFX allocations. With k=2, at least three agents are sources and eight goods are assigned. If all four are sources, they each hold a pair. Use the same one free good at all four targets and take a directed cycle. At every vertex of that cycle the substitution above works, a contradiction.

Suppose exactly three are sources. Call the fourth agent w. The sources hold three pairs or two pairs and a triple. For each free good f, draw a graph on the three sources. Include s → t if some f-claimant of t is reached from s on an ordinary envy path, allowing the empty path. Include all such choices. There are no loops. Each target has an incoming arrow, since every agent is reachable from an old source.

An arrow of one color cannot have a reverse arrow of the other color. The two witnessing old paths are disjoint. If they shared a vertex, continuing along the other path would make a claimant reachable from its target. Concatenation therefore gives a physical cycle with distinct labels.

Consequently both colors give the **same directed triangle**. In fact a two-cycle in one color would force the third source to supply both incoming arrows of the other color to those two vertices. Then neither can point to the third in the first color. Without loops or two-cycles each color on three vertices with positive indegrees is a directed triangle, and the two orientations must agree.

A witness path for an arrow is either empty or goes through w, because no old path can enter another source. If w is a claimant, it is reachable from just one source, since each target has just one incoming origin in both colors. Thus among the three arrows, at most one can need w in any choice of labels. When using such an arrow s → t, give s the old X_w it envies, and give w the preferred subset from t. In all other cases direct source claimants receive the proposed parcels. If w is unused, it keeps X_w.

Name the triangle A → B → C → A, with A and B holding pairs.

1. If A can directly claim at B for either label, substitute its leftover there. Assign different free goods to the other two arrows. A's unused item beats either label. This gives a disjoint, safe strict improvement on the physical cycle.
2. Otherwise the A → B arrow uses w for both labels. B → C and C → A are direct. Fix B → C with label f. If it needs only one old good of C, substitute B's leftover, then use distinct labels for A → B and C → A.
3. The remaining case has C holding a triple and B taking two old goods of C with f. Now Q_C is one item worth more than f to C. Use the C → A claim for that same f with Q_C substituted, keeping f for B → C. Use the other free good for A → B.

All cases contradict Pareto maximality. This proves k=1. The statement is about the maximum over partial allocations and does not require a nine-good existence theorem.

## One free good

If there are two sources, write j for the earlier and i for the later in priority. Every old vertex is reachable from a source. The claimant at i cannot be reachable from i. Thus there is an ordinary path from j to this claimant. Take its claimed parcel Pᵢ. If every one-good deletion of every nonsource bundle is valued by i at most as highly as the better of Xⱼ and Pᵢ, one of two exchanges works.

* If i prefers Xⱼ, shift this path, give its last vertex Pᵢ and give i the old Xⱼ. Only i may lose. All deletion tests hold, and j improves.
* If i prefers Pᵢ, first replace its bundle by Pᵢ alone. Agent i now covers Xⱼ and all relevant deletions. All old envy edges persist because i is a source whose utility has decreased. The claimant at i now envies it, so j reaches both i and every other vertex. Choose a newly released good h. Take a minimum preferred subset of Xⱼ with h added, evaluated at the **new** utility floors. Shift a simple path from j to the preferring agent and give that agent the new parcel. Every participant including j strictly improves from this intermediate state. Only i can lose relative to the original allocation.

The earlier agent j thus gains before any loss. A nonsource must therefore have some deletion strictly preferred by i to both Xⱼ and Pᵢ. It cannot be a singleton. As every source holds at least two goods, this proves there are at least three nonsingletons whether there are two sources or more.

Hence only the unordered size patterns (2,2,2,3), (1,2,2,4), (1,2,3,3) remain. Choose ordinary incoming edges at nonsources and a labelled incoming edge at every source. A directed simple cycle has at least two labelled arrows. Encode each target on it by its bundle size and a tag r, zero for an ordinary incoming edge and |R| for a labelled incoming edge. The code records cyclic order, with off-cycle sizes sorted at the end. Cyclic rotation preserves the pattern. These relabelings do not give any new information about the original priority.

The script circuits.py enumerates 142 such patterns. If all but at most one labelled arrow admit the singleton substitution, the cycle is impossible. This removes 55 patterns. In particular an all-source state of sizes (2,2,2,3) is impossible. If the triple is on the cycle and gives up two items its leftover suffices for the outgoing arrow. If it gives up one, the incoming arrow admits the substitution at its pair predecessor. At most one trouble spot remains. The other 87 patterns require further argument.

## A further exchange for two directly claiming sources

Here is an independent reduction. We keep its cases in the computer check as a cross-check. Suppose i and j each claim the other's source, and put

* Pᵢ = Rᵢ ∪ {f}, the safe parcel preferred by j, and
* Dᵢ = Qᵢ ∪ Rⱼ, the mixed parcel preferred by i.

Use the symmetric definitions at j. In i's row, Rⱼ is worth more than Rᵢ because Pⱼ beats Xᵢ and Qᵢ beats f. Also Qⱼ is worth less than f since i prefers Pⱼ to the unenvied Xⱼ. Thus i prefers Dᵢ to Xᵢ and values Dⱼ below Xᵢ. The same reasoning applies to j.

If either mixed parcel has size two, use it with the other agent's claim. Otherwise each has at least three goods. The two agents outside the cycle hold at least three goods together, so both mixed parcels are triples and the outsiders are a singleton holder s and a pair holder p. A triple Dᵢ has a universally safe pair for each of its three deletions. If no outsider prefers any such pair, give i its own favorite inclusion-minimal preferred subset of Dᵢ (minimize cardinality among subsets that improve i), giving Pᵢ to j. This works since j values all of Dᵢ below its old floor. Therefore some outsider prefers a pair of Dᵢ, and likewise for Dⱼ. The same outsider cannot do both since Dᵢ and Dⱼ repartition Xᵢ and Xⱼ, each worth less than that outsider's floor. Each outsider consequently blocks exactly one triple.

In fact each of i and j values its own best pair of its mixed triple above **both goods of the outside pair individually**. Suppose g in Xₚ beats i's best such pair. Then {g,h} improves i for any h in Dᵢ, since its value exceeds even Dᵢ. Choose the blocking pair in Dᵢ and let h be its complementary good. All new pairs below are safe.

* If p blocks Dᵢ, give p that blocking pair, give i {g,h} and give j Pᵢ. Keep s unchanged.
* If s blocks Dᵢ, give s that pair. Its old singleton has an incoming envy edge. If i envies s, give i that singleton, j the parcel Pᵢ and keep p unchanged. If p envies s, give p the singleton, i the pair {g,h} and j the parcel Pᵢ. If j envies s, give j the singleton, i the pair {g,h} and p its blocking pair from Dⱼ.

Each line gives strictly improved changed rows and uses each physical good at most once. This proves the assertion about g. Now let i be the later of the two sources in priority. If its best pair from Dᵢ covers every deletion of Pᵢ, give that pair to i and Pᵢ to j, leaving s and p alone. Only i could lose and all its deletion tests hold, contradicting lexicographic maximality. In particular this escape always works when |Rᵢ| = 1. The best pair covers both Rᵢ and f, since it is at least as valuable as each of Rⱼ and Qᵢ, both of size at most two.

Thus a surviving two-cycle must have a later source with |Rᵢ| = 2, whose own best pair in Dᵢ is worth **less** than f plus its favorite element of Rᵢ. This rules out the entire mutual single-item claim pattern, without assumptions on how the agents rank their favorite goods.

## Certificate semantics

The base masks denote four nonempty old bundles. A 4 in a competitor string denotes an unallocated good. At a tagged target the claimed r goods are first in its predecessor's order on the old bundle. A smaller subset with the free good is not preferred by any agent. Other bundles are sorted by the observer in the header, or by their respective owners when the header specifies 4. None of these orders compares different blocks. Only old EFX tests, the stated arrow assumptions, minimum-size bounds, sorting and the optional priority disjunction are permitted as facts in a final proof. Extra graph consequences used in discovery are derived by explicit lines during conversion.

The proof files use two priority rules. Rule 2 accepts partial improvements when every changed row improves. Rule 7 guards the improvement test by an explicit permutation, checking the first row whose physical bundle changes. The clause requiring at least one priority is included in the allowable context. Thus any actual priority after cyclic relabeling is covered. A complete competitor only has to be EFX₀. A projection mask may strengthen any test by using the old utility for a changed row and additionally requiring that row to improve. This strengthens the sufficient test for a competitor, so failure remains necessary at a counterexample.

See pages 7–9 of [the note](ten_goods.tex) for the signed names, integer certificates, and propagation hints. These cycle cases cover all rankings simultaneously. Counting a cycle as one of the original top-pair names would mix two different partitions.
