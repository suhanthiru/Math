# A fractional matching and one equation per branch

Let $T$ be a trivalent tree with the cities as leaves and all its cuts tight. The link paths in $T$ give the matrix $W$ with $W_{fe}=1$ if link $e$ uses tree edge $f$. Put
$$
                 P(T)=\{x\ge0:Wx=2\mathbf 1\}.
$$
Delete the city leaves **once**. Call the remaining tree $D$ and let $b$ count its degree-three vertices, called branches. A degree-one vertex of $D$ carries a cherry of two cities. A degree-two vertex carries one city. Assume at least four cities, as the three-city case is integral.

**Classification.** When $b=0$ every extreme point is a tour. When $b=1$ every extreme point is half-integral. When $b=2$ **either $3x$ or $4x$ is integral at each extreme point**. The lengths of the chains between branches are unrestricted.

## The matching representation at any number of branches

Each angle of $T$ has weight one by the adjacent three cut equations. In particular the link joining the two cities of a cherry is a unit. Remove all these fixed links. Construct an auxiliary graph with the remaining links as edges.

* Each cherry city has a single vertex, called its slot.
* Each city carried by a degree-two vertex of $D$ has two slots, one in each direction of $D$. Attach each incident link to the slot in the direction of its other endpoint.

Let $F$ consist of the nonnegative weights with sum one at every slot. Thus $F$ is a fractional perfect matching polytope with just the degree equations. Zero restrictions on links can be used throughout. Each extreme point of $F$ is made up of disjoint single edges of weight one and odd cycles of weight one half. Indeed a degree-one vertex of the positive support forces a single-edge component. In any other component the minimum degree is at least two and the number of edges is at most the number of vertices by independence of the support columns at an extreme point. This forces a cycle, which cannot be even by alternating perturbation.

Root $D$ at any cherry. At each branch $v$ let $K_v$ be the set of links between its two child directions and put $k_v=x(K_v)$. Then the equations missing from $F$ to give $P(T)$ are
$$
                          k_v=1\quad(v\text{ a branch}).
$$
If $b>0$ **any one** may be dropped. To verify this, each nonroot cherry sends mass two toward its parent. Along a chain the load stays constant because one unit terminates and one starts at each carried city. At a branch the upward load is the sum of the two child loads minus $2k_v$. There are $b+2$ cherries and the final load at the root cherry is two. Consequently
$$
                   \sum_v k_v=b \quad\text{throughout }F .
$$
The claimed equations give all tree loads two, including the leaf cuts after the cherry links are restored. The converse is immediate from the angle equations.

At $b=0$ the slots are bipartite by orienting all remaining links forward along the chain from one cherry to the other, with the two end cities at each end treated separately. An integral matching gives two paths covering the cities between the cherries and the two fixed links close them to one tour. At $b=1$ the matching description alone already suffices for half-integrality.

## Two branches

Write $A,B$ for the two arms ending at one branch away from the other and $C,D'$ for the corresponding arms of the second. Let $k$ be the weight joining $A$ to $B$. On $F$ it is also the weight joining $C$ to $D'$. In fact each outer arm has total exit weight two and the middle chain carries
$$
                              4-2k.
$$
This follows by the slot equations along each chain. It also follows by rooting at a cherry on either side and using the two branch load identities. In particular $0\le k\le2$. There is just the one additional section $k=1$.

**Both extreme levels are integral.** On $k=0$ neither pair of side arms has links between its members. Orient both left arms toward the middle, go forward on the middle chain and outward on both right arms. Every allowable remaining link goes from an outgoing to an incoming slot. Thus the support is bipartite at this level. On $k=2$ there is zero flow through the middle. There can be no city on the middle chain since one of its slots would need an incoming unit. All remaining links are within the two separate arm pairs. In each pair orient from one cherry to the other, again giving a bipartition. Both levels are faces when nonempty, proving the assertion for their vertices.

A vertex of the section is a vertex of $F$ or the intersection of an edge of $F$ with the section. Indeed a point in the relative interior of a face of dimension at least two admits a nontrivial two-sided perturbation keeping one additional equality. For a crossing edge the endpoint values are half-integral. The table gives all possibilities.

| Lower $k$ | Upper $k$ | Coefficient of upper endpoint | Common denominator sufficient |
|---:|---:|---:|---:|
| 0 | $3/2$ | $2/3$ | 3 |
| 0 | 2 | $1/2$ | 2 |
| $1/2$ | $3/2$ | $1/2$ | 4 |
| $1/2$ | 2 | $1/3$ | 3 |

The rows with a coefficient of one third use integrality at the corresponding extreme level. This excludes sixths which bare half-integrality of both endpoints would have allowed. The classification follows.

## Structural bounds for general $b$

For $b\ge1$ the matching description also gives the following bounds independent of chain lengths.

1. At an extreme point of $P(T)$, the sum of $\deg(v)-2$ over all slots of positive support degree at least three is at most $2(b-1)$. Indeed discard the isolated single-edge components. On the remaining slots, all of degree at least two, there are at most the number of slots plus $b-1$ links, by independence in the augmented system. Thus the exceptional slots are bounded in number, and on every intervening degree-two chain of the slot graph weights alternate between $t$ and $1-t$.
2. Every component which is an odd cycle in that support uses an edge of some $K_v$. Deleting all $K_v$ leaves a bipartite graph by orienting toward the root cherry. An odd cycle component uses weight at least one half from the total $b$ on these disjoint sets, so there are at most $2b$ such components.
3. A common denominator at any extreme point is at most $2(2b)^{b-1}$. Write the point as a positive combination of affinely independent vertices of $F$, for example by removing affine dependences. Their vectors $(2k_v)_v$ must also be affinely independent, since otherwise varying their coefficients in both directions preserves the section while changing the point. These are nonnegative integral columns of sum $2b$, so there are $q\le b$ of them. Select $q$ independent rows including the all-ones row and $q-1$ coordinate rows. The resulting determinant has absolute value at most $(2b)^{q-1}$. Indeed after scaling the coordinate rows by $1/(2b)$ the columns lie over the unit simplex, and by multilinearity the maximum absolute determinant occurs at simplex vertices, where it is at most one. The target right side is integral. Cramer's rule and the half-integrality of the matching vertices give the claim.

The [checker](check_branch_matching.py) compares the two augmented equation spaces on 52 trees, verifies the interpolation table and tests the extreme examples of common denominator three on eight cities, four on nine, and six on eleven. The first two have two branches. The third has **three** branches and contains a weight $1/6$, so the classification cannot simply be extended unchanged. The original unrestricted problem and the case of arbitrarily many branches in a trivalent tight tree remain open here.
