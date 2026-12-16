# Structural proof plan and checks

We seek the stronger connected simple subcubic statement, to permit reductions:
the fourth class can be as small as possible and avoid vertices of degree <3.
This is a working document. See the manuscript for final statements.

* Minimize the number of uncolored edges of a partial proper 3-edge coloring.
  Fill degree deficits by private leaf edges (for this analysis only).
  No hole touches another. Each has a type, the common color at its ends.
  The other two colors give a connecting alternating path; otherwise swap.
  This path with the hole is an odd cycle; it can be rotated arbitrarily,
  choosing either assignment of missing colors. A second hole cannot touch
  that cycle (rotate into it), so spokes are all the type. Cycles are disjoint.
  Take the counts of X then Y lexicographically largest at that minimum.

* A direct link between distinct cycles joins equal types. At both ends of
  the link put incident holes missing the same new color and recolor the
  link. This changes both types to the new color, so all links have type X.
  No neighboring positions link to different cycles (use two changes to fill
  their common hole; exterior holes allow either missing color). No two
  adjacent positions match adjacent positions, by a four-edge swap.

* Indirect contacts are meetings of spokes at a common center off the
  cycles. Distinct types. Swapping these two spokes after arranging the
  incidents changes the two types by transposition. In either this switch
  or a direct switch, each new defect cycle contains the switching position
  and BOTH its old cycle neighbors (one via its hole, one via the third
  color); any cycle not participating is unchanged.

* A directly linked position cannot be adjacent to a centered position:
  use a center swap to change the latter spoke to the other type, a direct
  change to make the first the third color, fill their common hole. Similarly
  adjacent centered positions cannot see different other types: choose those
  two swaps and fill their common hole. Adjacent centers are consequently
  binary. If the other type ranks lower the partner cycle must be the same:
  otherwise swap both center pairs using a connecting two-color path across
  the high cycle (alternate through its intervening edge), promoting two
  lower cycles. Arrange the high hole away from these two positions.
  Direct links two apart to DIFFERENT cycles are impossible: perform a
  switch at the first link. Its new cycle still contains the intervening
  neighbor with its outgoing edge to the second position now a spoke. The
  second position links onwards to a third, unchanged cycle. It is outside
  the new cycles at the ends of that length-two route (types/spokes).
  This gives a direct position adjacent to a centered one, impossible.

* Key projection: at a center between X-cycle C and lower cycle L switch
  their spokes. If a neighbor on L has a center to a DIFFERENT X-cycle D,
  the latter center is on L's new cycle (neighbor now has an old spoke
  colored type(L), part of the new two-color circuit). Thus the position
  on D suddenly has a direct link to the new L-cycle. If it was two steps
  from a link to A, then A=C, else distinct direct targets two steps apart.
  Use this in both directions. Do not assume lex optimality after direct
  switches: the local direct/indirect separation uses only minimality.

* Each cycle with links is dense (no pair of consecutive nonlinked positions)
  or sparse. A dense cycle has one partner, no centers. An isolated pair of
  dense cycles is a finite local problem: a cycle edge blocks at most twelve
  other cycle edges. Enumerate partners 5,7,9,11 with no neighboring
  positions matching neighboring positions and no consecutive unlinked slots.
  If both cycles have a pair of compatible choices we are done. Else ordinary
  or packing recoloring on the union, keeping all remaining spokes X. Check
  possible chords; no outside interaction. Treat Petersen, Tietze and two
  two-port gadgets (orders 10 and 12) separately by minimality. Replace a
  gadget by ONE degree-two vertex, so induction provides two distinct
  ordinary boundary colors. Among the old minimum partial coloring's two
  equal stubs retain one, dropping two holes inside in exchange for one new
  hole at the new vertex. Lifting adds only one internal special with both
  endpoints at distance at least two from both ports.

* Sparse cycles choose a consecutive nonlinked pair. This never conflicts
  with another such pair. A neighboring dense cycle has at most two
  positions to avoid (from links next to the chosen pair), possible since
  length at least five. For sparse cycles with exactly one link and for
  cycles with none, use a flexible choice: take a pair without centers
  when possible, or reserve one of two centers in a run leading to a single
  lower cycle, or defer a whole cycle pointing to one lower cycle. For one
  link the path of nonlinked slots has even length and begins and ends with
  noncentered slots; if no free pair there is a centered run of length >=2.
  Every flexible choice involving two candidate centers forbids at most one
  edge of the lower cycle. The forbidden edges are a matching.

* Each remaining sparse X-cycle points to any one of its direct neighbors A.
  There exists a link to A followed (in one direction) by >=2 nonlinked
  positions, by spacing between different partners, or by sparsity. Take
  the first two such positions. Only the second may have a center; if it
  does this is a fixed use two steps from a link to A. Choose arrows without
  mutual pairs except across a multiple link: in a closed component, use a
  circuit if possible, else a tree leaf has multiplicity at least two. In a
  mutual pair C,A with multiple links and both causing fixed center use,
  keep C's choice and have A choose an edge incident to a different link to
  C that avoids the matched vertex of the first. It can meet only C's cycle
  at short distance and does not conflict with its choice. If either has
  no center use do nothing. At most one fixed use per cycle, no mutual
  arrows between fixed uses.

* Block the positions on lower cycles meeting fixed uses. They form an
  independent set on each lower cycle by projection (two consecutive fixed
  effects force mutual arrows). A block adjacent to a slot of a flexible
  X-cycle forces the fixed arrow to point to that cycle. A flexible X-cycle
  has <=1 direct link, hence at most one pointing neighbor and one such block
  per lower cycle. Thus no forbidden edge can be flanked on both sides by
  blocks. On Y, mark also centers with Z. These cannot be next to a block
  nor to any forbidden X-pair slot, by different-type separation. A run of
  >=2 marked Z contacts gives a flexible choice (or deferred whole cycle).
  If none, all excluded positions together are independent, so some pair
  survives by oddness. If none is usable because of forbidden edges, each
  consecutive available interval has length at most two (forbidden matching).
  One has length two and is flanked by blocks, impossible. On Z apply the
  same argument with no lower marks, adding Y-forbidden pairs which cannot
  abut any block. Resolve choices Z,Y,X in reverse order.

Low-degree supplement: a spoke to a private leaf is freely changeable.
It can only be on an X-cycle by lex maximality. It cannot be next to a
direct link, center or another private leaf (two changes filling a hole).
It cannot be two steps from a link or a private leaf: change this spoke to
Y and use the new intervening spoke ending either in a center or at a
vertex with a private leaf of its own. The latter spoke may be changed by
swapping with that leaf edge. A cycle with any private leaf chooses the two
positions just after such a leaf. This involves no link and at most one
center use with a witness leaf two slots back. Projection for such a use
prohibits adjacency on a lower cycle to ANY center of a different X-cycle.
In particular these cycles require no arrows. In an arrow component we
allow arrows to these as terminals. No hole will be incident with a private
leaf spoke. Dense cycles have no such spokes.

Isolated-triangle contractions do not increase resistance: if the three
external colors at a damaged triangle are all equal, flip one external
two-color component in the graph outside the triangle (split off its
vertices first). At most two such stubs lie in that path, leaving a single
repetition. Delete one duplicate when contracting. Triangles in diamonds
can never be hole cycles, since two identical spoke colors would meet.
