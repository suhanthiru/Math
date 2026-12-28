# Why local choices must sometimes depart from the fractional weights

In this eight-city example, a distribution over partial cycles can meet the desired average for every link. Requiring the same proportions locally at all active nodes makes that impossible. This limits one strategy for the four-thirds conjecture. The general conjecture remains open.

The cities are the leaves of a tree with three branches at each internal node. Each link between two cities follows the unique tree path between them. An angle is a pair of branches at a node. A link uses that angle when its path crosses between those branches. Let $W_{fe}$ indicate whether link $e$ traverses tree edge $f$. The fractional link weights satisfy $Wx=2$ on each tree edge.

We seek a random vector $O$ of nonnegative integer link counts. Each tree edge must carry either zero or two traversals, and no two unused edges may meet. The target is

$$
\mathbb E O=8x/9. \tag{1}
$$

Each edge then carries an average of $16/9$ traversals, so its chance of being unused is $1/9$. At each internal node the three possible omissions are mutually exclusive. The probability of no omission, called activity, is therefore $2/3$.

At each trivalent node use the following local outcomes.

* In an active outcome use one link in each of its three angles.
* In an inactive outcome use two links in one angle, possibly twice the same link. The remaining direction is missing.

For every direction the interface outcome is the unordered multiset of the links in that direction, either a pair or empty. Give the local outcomes nonnegative masses adding to one at each node. For each internal tree edge require the probabilities of **each interface outcome** to agree at its ends.

**Local description.** This system projects exactly onto the laws of multisets $O$ on the support with $W_f O$ equal to zero or two for every tree edge $f$, in which the missing edges form a matching. More precisely it describes exactly the possible collections of node marginals of such laws.

To see this, conditionally attach node outcomes down the tree, matching the full interface outcome to the parent. Each copy count propagates unchanged along the whole path of its label. This gives global multiplicities. Conversely at a trivalent node three loads two imply that each angle has one link, while loads two, two, zero require both links in the angle between the two positive directions. No other case occurs. For rational data with common denominator $d$ the same construction works by permuting $d$ rows at each child, keeping the original denominator.

In fact each component of the remaining tree that has an edge carries one cycle through all its leaves, allowing a doubled edge as a two-city cycle. The remaining tree has internal degrees two or three, and any original leaf still incident to an edge has $O$-degree two. To see connectivity, each remaining tree edge is traversed by exactly two links. At a trivalent node, any cycle passing through must use an even number of copies across each incident tree edge. It therefore uses the entire triangle of angles. The same argument at a degree-two node forces both copies there. Propagating this observation covers the component.

For $m$ support links there are $O(m^3)$ local outcomes per node and $O(m^2)$ possible outcomes on each interface. Each mean $\mathbb E O_e$ may be computed at just one node on its route.

## Why one cannot impose proportional choices at active nodes

Consider the eight-city point below. Let $A,B,C,D$ be the internal nodes adjacent to leaf pairs $02,47,13,56$, respectively. The other nodes are $L$ adjacent to $A,B,R$ and $R$ adjacent to $C,D,L$. In link order
$$
          02,04,06,13,15,17,23,27,36,46,47,56,57
$$
the digits of $3x$ are $3213212111331$. Here is a law for (1). Each string gives the counts in a row.

| Copies out of 27 | Row |
|---|---|
| 2 | 0001011100020 |
| 1 | 1101011000120 |
| 1 | 1012000101100 |
| 2 | 2001010011100 |
| 3 | 1011101000210 |
| 3 | 1101101001010 |
| 3 | 0110110000110 |
| 3 | 1101100110110 |
| 1 | 0001101101110 |
| 3 | 1101101000101 |
| 1 | 1012000100011 |
| 3 | 1100001010111 |
| 1 | 2002000001111 |

Let $d_i$ indicate a missing edge at leaf $i$ and $d_C$ a missing edge from $C$ to $R$. Write $I_{v,e}$ for the multiplicity of link $e$ if $v$ is inactive and zero otherwise. Every eligible row satisfies
$$
 d_1+d_5+d_6+d_C
   +I_{B,46}+I_{C,17}+I_{R,17}+I_{R,36}
   +I_{L,06}+I_{L,17}+I_{A,27}\ \ge\ 1.                             \tag{2}
$$
This is a finite inequality. The [exact checker](check_local_angles.py) constructs all rows by attaching matching local outcomes from the root and verifies (2) on all 39. Independently it generates every even set of links, adds every possible collection of doubles respecting the tree loads and obtains exactly the same rows.

If given activity each angle used label $e$ with probability $x_e$, condition (1) would give $\mathbb E I_{v,e}=2x_e/9$. Each of the seven labels counted with its node in (2) has weight $1/3$. Thus the left side would have mean $4/9+14/27=26/27$, a contradiction. In particular the inactive outcomes must supply additional mass on some of these specific node and link pairs. This restriction already arises without any marks. The existence of (1) on arbitrary trivalent tight trees remains open here.

Run `python -B check_local_angles.py` in this directory with assertions enabled.
