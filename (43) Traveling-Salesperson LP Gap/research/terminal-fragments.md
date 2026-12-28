# A two-terminal fragment as a lower-bound certificate

Research note, 28 December 2026. Here is a quantitative variant of the joint path inequality and finite enlargement argument. It allows a deficient terminal cut and it preserves the unweighted graphic class. It also gives a test for attempts to represent a long fractional link by an unweighted graph.

This draft uses the cut relaxation on the support graph. Its value is a lower bound for the tour cost. To compare with the metric subtour relaxation, the argument uses the standard equivalence of cut and subtour optima for metric costs. No violating graph is known from these tests.

## Data and a one-link repair

Let $H$ be a connected positively priced graph with designated distinct cities $s,t$. Let $b$ bound the price of each physical link. Write $P$ for the cheapest connected spanning multigraph with odd set $\{s,t\}$ and $C$ for the cheapest connected spanning even multigraph. A nonnegative vector $y$ of price $f$ has

* weight at least two on all nontrivial cuts not separating $s,t$,
* weight at least $z$ on every cut separating them, where $0\le z\le1$.

There is at most one unoriented cut of weight less than one. Indeed orient two such shores to contain $s$ and exclude $t$. Their nonempty symmetric difference omits both terminals, and its cut weight would be less than two. Raise any cheapest crossing link on that deficient cut to cover its shortfall to one. Write $F$ for the resulting cost, so $F\le f+(1-z)b$. If no repair is needed, $F=f$. These cut systems impose no degree equations.

## A finite construction

For $\Delta=|P-C|$ define
$$
 (N,B)=
 \begin{cases}
   (2P-C,\ F+\Delta),&P\ge C,\\
   (3C-2P,\ F+2\Delta),&C\ge P.
 \end{cases}
$$
For any integer $r\ge3$ form a chain of $r$ copies of $H$, identifying the successive $t,s$ terminals. Use the repaired vector on each copy. Close the chain as follows.

* If $P>C$ add one return path of price $r\Delta$.
* If $P<C$ add two internally disjoint return paths, each of price $r\Delta$.
* For equality identify the two extreme terminals.

Use unit LP value on every return link. In the weighted case use at least two links on each return path and subdivide equally until each price is at most $b$. In the unweighted case use unit-price links, which is possible since $\Delta$ is integral. All new internal vertices are distinct. The shortest-path metric of this graph has LP cost at most $rB$ and tour optimum at least
$$
                             rN-2b .                               \tag{1}
$$

The LP assertion follows by checking the cuts. Splitting a copy without separating its terminals pays two, as does separating the terminals of at least two copies. If exactly one copy splits and separates its terminals, it already pays one and at least one return path crosses the cut. Under identification such a split is impossible. A cut splitting only added paths pays at least two.

For the walk assertion consider internal terminal parities in each copy. Each copy has the same parity at its two terminals by the handshaking lemma. Adjacent copies agree because the shared vertex has even degree. An odd copy is connected. An even copy can be disconnected into two components containing the two terminals separately. Such a pattern has price at least $C-2b$, since one link across the components taken twice suffices to join them. At most one copy can be disconnected, or the portion between breaks would be isolated. Each return path of odd parity costs at least its price, and one of even parity costs at least twice its price less $2b$ since at most one link can be missing.

With one return path its parity agrees with that in the copies. The odd case costs at least $r(P+\Delta)$ and the even case at least $r(C+2\Delta)-2b$. A missing return link cannot coexist with a broken copy. With two return paths and odd copies one return is odd and one even, giving at least $r(P+3\Delta)-2b$. With even copies the two returns have like parity and cost at least $2r\Delta$ in total. This uses the equal subdivision into at least two links on each path when both are even. The total is then at least $r(C+2\Delta)-2b$. Under identification the lower bound follows directly from the copy prices. These are exactly (1).

Consequently any class-wide bound $\Gamma$ implies $N\le\Gamma B$. When $\Gamma=4/3$ the two signs of $P-C$ give the same criterion
$$
                           2P+C\le4F.                               \tag{2}
$$
Conversely a strict failure with $d=2P+C-4F>0$ yields a strict metric counterexample for **every** $r\ge3$ with $r>6b/d$. This includes a graphic counterexample when $H$ is unweighted. The finite order in that case is $r(|V(H)|-1)+1$ plus the number of new interior vertices on the return paths, subtracting one city for endpoint identification if there are no returns.

## Obstruction to an individual link replacement

Suppose the intended link has length $\ell>b$ and fractional load $z<1$. Suppose a proposed replacement has the cut data above with
$$
 f\le A+z\ell,\qquad
 P\ge 4A/3+\ell,\qquad C\ge 4A/3+2\ell .                           \tag{3}
$$
Here $A$ is base LP cost assigned to the gadget. The last two inequalities would charge the intended length on an odd traversal and twice the length on a connected even traversal, while covering the base at factor four thirds. No hypothesis is needed on its disconnected traversal cost. The one-link repair gives
$$
   2P+C-4F\ \ge\ 4(1-z)(\ell-b)>0.
$$
Thus the replacement itself yields a counterexample with the explicit size parameter
$$
                 r\ge3,\qquad r>3b/[2(1-z)(\ell-b)].
$$
For unit-price links take $b=1$. These are exact alternatives. This does not unconditionally exclude a gadget satisfying (3), since finding one would settle the conjecture in the opposite direction. Nor does the argument require that a more general reduction use (3) for every link.

The [finite checks](check_terminal_fragments.py) include both signs, equality, a broken interior and a terminal cut with fractional deficit.
