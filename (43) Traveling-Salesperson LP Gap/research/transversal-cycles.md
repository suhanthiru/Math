# Exact reduction to packing directed simple cycles

We give a reversible construction for the **unrestricted** metric problem. It has two permutations on the same finite set. The first consists of equal-length cycles, called rims. Call a directed simple cycle **transversal** if it visits every rim. The only capacities in the first test are on the second permutation. One can also impose an exact number of uses of every arc of the first permutation, or require an integral cycle decomposition after a scale change.

For a rational subtour point $y$ on $n\ge3$ cities let $\beta(y)$ be its least factor for a law of walks on its support. Recall that a walk is a connected spanning even multigraph. The metric equivalence says that $\beta(y)\le4/3$ for all such points is equivalent to the metric conjecture. One always has $1\le\beta(y)\le2$, by counting edges and by doubling a random spanning tree with marginals $(1-1/n)y$.

Here the factor is the smallest number b for which a probability distribution on walks has expected multiplicity at most b times y on each edge. The reduction below concerns a fixed feasible fractional point. The metric equivalence is background.

## The two permutations

Choose a multiple $q$ of three with $q\ge6(n-1)$. Choose any positive integer $h$ such that $h y_{vw}/2$ is integral for each city pair. Set $D=q^2 h$.

* Give each city $v$ a cyclic list of $q$ blocks. Between **every** block of $v$ and **every** block of $w$ put $h y_{vw}/2$ labelled steps in each direction. Each block has $qh$ steps entering and as many leaving.
* Make one position for each departure, and pair incoming steps bijectively with departures at their arrival block. Let $Z$ take each departure to the departure paired with its arrival. We can and do choose $Z$ to be one cycle, by an Euler tour of the connected balanced block multigraph.
* Order the positions within each block arbitrarily. Write $R$ for the successor permutation around the $n$ city rims of length $D$. Let $L=RZ$, so $L(i)=R(Z(i))$.

Use both arcs $i\to R(i)$ and $i\to L(i)$ at every position. This digraph has two incoming and two outgoing arcs at each position. An $L$ arc changes rims and its associated step gives both a departure block and a receiving block. That receiving block contains $Z(i)$, even when $L(i)$ is already in the following block. The property that $R^{-1}L$ is one cycle will give extremality in the undirected version. All packing conclusions hold for any of the above orders and pairings.

## Fractional and exact tests

Let $\tau$ be the largest total weight of transversal directed simple cycles under capacity one on each $L$ arc, with no constraint on $R$ arcs. Then
$$
                            \boxed{\ \beta(y)=D/\tau.\ }                   \tag{1}
$$

At factor four thirds, the following conditions are equivalent.

1. $\beta(y)\le4/3$.
2. There is a packing of weight at least $3D/4$.
3. There is a packing of weight exactly $3D/4$ using each $L$ arc with weight **one** and each $R$ arc with weight **$D/4-1$**.
4. With permutation matrices indexed by outgoing rows, the following doubly stochastic matrix is a convex combination of permutations each having one nontrivial cycle which visits all rims, and fixing every other position.
$$
         \frac23 I+\frac{D-4}{3D} R+\frac4{3D} L.                         \tag{2}
$$
5. The same matrix is a convex combination of permutations $\pi$ for which $R$ and $\pi$ generate a transitive action, allowing arbitrarily many nontrivial cycles in $\pi$.

Furthermore at fixed $q$ and all sufficiently divisible $h$, item 3 can use an **integral** packing. Equivalently put one copy of every $L$ arc and $D/4-1$ copies of every $R$ arc into a directed multigraph. Its in-degree and out-degree are both $D/4$. The question is whether its arcs can be partitioned into $3D/4$ transversal directed simple cycles. Existence for even one allowed scale implies item 1.

## Projection

A transversal cycle gives a closed walk visiting all cities by recording its steps between rims. Ignoring directions, any law obtained by normalizing a packing of weight $t>0$ has expected edge counts at most $D y/t$, since there are $D y_{vw}$ arcs altogether between those rims. Thus $\beta(y)\le D/\tau$ and item 2 implies item 1.

The normalization in item 3 gives precisely (2) by fixing the unused positions of a cycle. This proves item 4 and hence item 5. Conversely under item 5 every permutation of positive probability is supported on the displayed entries. Project all its inter-rim arcs. The result is balanced on the cities, and connected because the orbits of $R$ are exactly the rims and the joint action is transitive. The means are $4y/3$ by (2). This proves item 1 again.

## Lifting an arbitrary cover to one simple cycle

Let $1\le\alpha\le2$ and suppose $\beta(y)\le\alpha$. First reduce walk multiplicities by pairs to at most two. Then for each old edge add two copies with probability
$$
                (\alpha y_e-\mathbb E W_e)/2,
$$
where the expectation is before the additions. This is in $[0,1]$ and gives final means exactly $\alpha y$. The counts are at most four. Take an Euler circuit of each resulting walk, orienting it by a fair reversal. Each directed step type $v\to w$ has expected count $\alpha y_{vw}/2$. Treat individual occurrences as distinct.

At city $v$ there are $j_v$ visits of this circuit, with $1\le j_v\le2(n-1)$. Each visit pairs an arrival with the following departure. Give these visits separate intervals of blocks as follows.

* Put the $2j_v$ events in distinct blocks in cyclic order, an arrival followed by its paired departure, then the next arrival and so on. The positive forward distances in blocks from arrival to paired departure must sum to $q/3$, and those from departure to next arrival to $2q/3$. Both positive integer compositions exist by the bound on $j_v$.
* Rotate all blocks of this city by a uniform offset, using independent offsets at different cities.
* For every directed step of the circuit choose uniformly a representative among the steps between the specified departure block and the specified arrival block. Use its $L$ arc. No two occurrences can compete for a departure or an arrival position, by the distinct blocks at each city.

If a step arrives at the position $j=Z(i)$ before the shift by $R$, the chosen $L$ arc lands at $R(j)$. Follow $R$ from there up to and including the next departure position $k$, then take that outgoing $L$ arc. The positions used at that visit are exactly the cyclic interval $(j,k]$. It may consist of just one position. Distinct intervals are disjoint, because the unshifted arrivals and departures alternate in different blocks. The successor along these arcs follows the original Euler circuit, giving **one simple cycle**, transversal since the walk was spanning.

For each fixed representative arc, uniform block choices at its two ends and uniform selection in the block pair give probability
$$
            \frac{\alpha y_{vw}/2}{q^2(h y_{vw}/2)}
                     =\frac{\alpha}{D}.
$$
Thus giving this law total weight $D/\alpha$ proves (1) by taking $\alpha=\beta(y)$.

For the other arc frequencies write $a_i$ for the indicator that position $i$ is used. Then
$$
 a_{R(i)}-a_i
   ={\bf1}_{\{\text{selected step arrives at }i\text{ before shift}\}}
     -{\bf1}_{\{\text{selected step departs at }i\}}.
$$
The two indicators have the same mean $\alpha/D$. Hence $\mathbb E a_i$ is constant along a rim. In every row exactly $q/3$ first positions of blocks on this rim are used, by the prescribed sum of distances of the intervals. Thus $\mathbb E a_i=1/3$ everywhere, and each $R$ arc has probability $1/3-\alpha/D$. At $\alpha=4/3$ this proves item 3.

## Integer counts at a sufficiently divisible scale

For item 1 take a rational law on oriented Euler circuits after saturation. This exists by feasibility of the rational cover system with reduced counts, followed by the rational additions and reversal. Fix the allocations to blocks before rotation for each circuit. Consider the rational law including all $q^n$ rotations, **before** selecting any representatives. For all sufficiently divisible $h$, the number $3D/4$ times every atom probability is an integer. Make that many copies of each atom.

In each ordered pair of blocks the number of requested steps is exactly
$$
                  (3D/4)\,(2y_{vw}/3)/q^2=h y_{vw}/2.
$$
Assign the available steps bijectively to the requests. No choice of representatives changes the interval argument. Every $L$ arc occurs once. Counting arrivals and departures instead of taking expectations above gives occupancy $D/4$ at each position, hence $D/4-1$ uses of each $R$ arc. This proves the integral assertion. Only pairwise independent uniform offsets are needed, so the number of atoms in this existence proof can be reduced.

## A cubic extreme point and three local patterns

Make two cities $A_i,B_i$ per position. Give $A_i B_i$ value $1-1/D$, $B_i A_{R(i)}$ value one, and $A_i B_{Z(i)}$ value $1/D$. Call them heavy, unit and light respectively. Each rim is tight, with one light incidence per city. This is feasible by the rim cut argument. In detail, an unsplit cut projects to $y$. Splitting two rims costs at least $4(1-1/D)$. For a single split rim with intact rims on both sides there is weight at least one between the two sets of intact rims by the old cuts and degree equation at the split city. With all intact rims on one side the other shore induces a forest. The fractional links form one alternating cycle since $Z$ is one cycle. All two-sided changes vanish on units and zeros, alternate on this cycle, and vanish by a tight rim cut. Thus the point is extreme.

Under item 4 put one copy of every rim link in the walk and then use the extra copies given by the nontrivial cycle. Specifically give the unit ending at $A_i$ one extra copy when $a_i=1$, give $A_iB_i$ one extra copy for a used $R$ arc there, and use each light link once for its selected $L$ arc. At either physical city the possible multiplicities in order (unit, heavy, light) are just
$$
                       (1,1,0),\quad(2,2,0),\quad(2,1,1).
$$
The unit count equals the sum of the other two. Parity and all budgets follow exactly. Every interior is connected, and even removing all copies of any one rim link leaves the whole walk connected. Conversely ordinary domination on this extreme point already implies item 1 by contracting the rims. In particular one may impose all these local restrictions and the one-cycle property in an equivalent version of the unrestricted conjecture.

The [checker](check_transversal_cycles.py) builds the permutations and actual cycles, verifies the integral multiplicities and exercises the projection and the local patterns. This reduction gives no universal lower bound of $3D/4$ on $\tau$.
