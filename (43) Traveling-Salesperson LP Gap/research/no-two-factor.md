# A tour that retains any degree-two graph can cost too much

Research note, 28 December 2026. A mixed choice of even and odd subdivision lengths on the three-arm construction below removes the hypothesis about expected degree-two counts. The bounds below hold for **each** walk individually. In particular, choosing the degree-two graph after seeing the entire walk does not help.

These are results for the support graph. A degree-two multigraph uses only available links, with doubling allowed. A walk is a connected spanning even multigraph. The restriction in the theorem concerns containment after expansion in the support graph. A Hamiltonian tour in a metric completion need not retain any such subgraph after expansion.

## Construction with equal lengths

Build a loopless cubic multigraph $H$ with two hubs and three internally disjoint arms from one hub to the other. Each arm has four internal vertices in order. Along it the five successive steps have multiplicities
$$
                              1,2,1,2,1.
$$
The three multiplicity-one steps of an arm form its **class**. Any two members of a class form an edge cut. There are $r=14$ vertices and $m=21=3r/2$ links.

Replace every vertex by a triangle of half links and give the three incidences separate corners. Replace each link of $H$ by a path of $L$ unit links between its assigned corners, with fresh interior cities. We take $L$ odd. These paths will be called spokes. The expanded support is simple and has $3r+(L-1)m$ cities. It gives a subtour point. Before subdivision a cut splitting two triangles already has weight two. A cut splitting exactly one triangle has weight one there and must cross a unit as $H$ stays connected upon deletion of that vertex. A cut splitting none uses bridgelessness. Unit subdivision preserves all cut requirements.

Color each class with its own color, and color each parallel pair with the other two colors. In the row indexed by a color double each spoke of that color and use each other spoke once. In every triangle use the two links through the doubled corner. All triangles are connected, all degrees are even, each unit has totals $1,1,2$ and each half link totals $1,1,0$ up to order. This proves the ordinary cover for all $L$.

## Statement and prices

Use the cubic multigraph $H$ with $r=14$ vertices and $m=21$ links described above. Its two hubs are joined by three arms, each with successive multiplicities $1,2,1,2,1$. The three single links of each arm form a class. Expand vertices to half triangles and links to unit spokes as before. Now give the **nine class members even lengths** and the other twelve spokes odd lengths. Write $L_e$ for these lengths. All these points still have the ordinary three-walk cover by the three colors of $H$, irrespective of subdivision lengths.

Give each triangle link price one. Let $W$ contain any spanning degree-two multigraph $D$.

1. If $W-D$ consists of doubled links, the triangle links of $W$ alone cost at least **29** against fractional triangle cost **21**. Thus the method requires at least $29/21$ in the domination test. Lengths two and one give a 51-city example.
2. Allow **any** additions. If every $L_e\ge L>2$, set $c=3L/(L-2)$ and price each individual link on spoke $e$ at $c/L_e$. Then
$$
             \frac{\operatorname{price}(W)}{\operatorname{price}(x)}
                 \ \ge\ \frac43+\frac{L-2-3r}{m(4L-2)}.             \tag{1}
$$
Lengths 46 and 47 give 999 cities and a bound $4/3+1/1911$. The lower bound tends to $4/3+1/84$.

The ordinary three rows all cost exactly $4\operatorname{price}(x)/3$ for the second prices. They use 28 triangle links each and double precisely one of the three color classes of seven spokes. By (1), none of those three walks on the 999-city example even contains a spanning degree-two multigraph. This is a limitation of completing degree-two graphs by additions. It is not an unrestricted TSP lower bound above four thirds.

## The parity count

Write $X$ for spokes on which $D$ alternates between zero and two. Elsewhere it is single along the whole spoke. At each triangle one or three incident spokes are in $X$, since the single spokes have even incidence. Let $b$ count the triangles with three. Then $|X|=r/2+b$. Any pair of links in one class is a cut in $H$, so $X$ contains each class in full or misses it entirely. The number $h$ of included classes is either one or three by the hub equation.

Call an end of a spoke **full** if it already has two copies of the incident unit link in $D$. No link of its triangle is used there in $D$. A member of $X$ of even length has one full end. A member of odd length has two or none. Write $B$ for the odd spokes with two full ends and $s$ for the total number of full ends. The identities
$$
       s=2|B|+3h,\qquad
       D_{\rm tri}=3r-(m-|X|)-s=2r+b-s                             \tag{2}
$$
follow by summing the degrees on triangle corners. Here the subscript counts all copies of triangle links.

## Paired additions

Identify the cities of each spoke, leaving one node for each link of $H$. The projection of $D$ has at least
$$
                         k\ \ge\ |B|+1+2h-b/2                      \tag{3}
$$
components. To see this, the nodes corresponding to $B$ are isolated. Remove the $3h$ class members in $X$ from $H$ to form $H'$, keeping all other links. Each remaining node of the projection outside $B$ can be assigned to one component of $H'$. A removed link has a unique end that is not full, so assign it to the component of that end. A retained link has both ends in the same component. Projected triangle links cannot pass between different assignments, since they avoid full ends.

With $h=1$, $H'$ has three components, each with at least two vertices. With $h=3$ it has eight components, two singleton hubs and six two-vertex components. A component receiving no node must have all its vertices counted in $b$. Indeed any single spoke incident to any of its vertices gives it a node. In the first case at most $b/2$ components receive none. In the second case at most $b/2+1$ receive none. Both give (3).

The added triangle count is at least $2(k-1)$ by connectivity. Together with (2) this gives
$$
          W_{\rm tri}\ge 2r+b-s+2|B|+4h-b=2r+h\ge29.
$$
If desired, taking sufficiently small positive prices on the spoke links still gives a strict four-thirds obstruction to this restricted method.

## General additions

A full end is touched if $W$ uses any triangle link there. Each member of $B$ has at least one end touched. On every included class, at least two of its three full ends must be touched. Otherwise two spokes in this class cannot connect their end triangles, isolating the portion between them. Therefore the number $t$ of touched full ends satisfies
$$
                       t\ge |B|+2h,\qquad 2t\ge s+h .
$$

Let $u$ count the spokes single in $D$ and even in $W$. A triangle with just one incident member of $X$ needs at least two added links for a touched full end, except that each of its single spokes changing to even parity can save one. There are at most $2u$ such incidences. This uses even total parity on the three spokes, and even degree at the touched corner. A triangle with three members of $X$ and $j$ touched full ends needs at least $\lceil j/2\rceil\ge 2j-4$ added copies. Consequently
$$
          W_{\rm tri}\ge D_{\rm tri}+2t-4b-2u
                         \ \ge\ 2r+1-3b-2u.                       \tag{4}
$$
A spoke in $X$ costs at least $c(2-2/L)$ in $W$. For even parity this follows from at most one gap. For odd parity all links occur and at least $\lfloor L_e/2\rfloor$ have at least three copies. Each spoke counted by $u$ costs at least $2c$, and all other single spokes cost at least $c$. Thus
$$
       W_{\rm spoke\ price}
         \ge cm+c(1-2/L)(r/2+b)+cu
         = cm+3r/2+3b+cu .
$$
Since $c>2$, adding (4) and dividing by $m(1+c)$ gives (1). The [checker](check_no_two_factor.py) tests the component bound and the local parity and price counts.

Run `python -B check_no_two_factor.py` from this directory with standard Python.
