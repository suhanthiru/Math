# A small-exchange theorem in fractional weight

Let a feasible point have a binary tight hierarchy. At each link of the tree of triangles, orient the two partitions of the weight-two interface into unit bundles so that the smaller exchange is used. Its size means the $x$-mass moved from one group into the other, measured in **one** direction. Both directions have equal mass. Suppose all these sizes are at most $h=1/6$. There is no denominator or cardinality restriction. Then $4x/3$ dominates a distribution of spanning connected even multigraphs, with every unit edge present in every outcome. In fact the law can have mean exactly $4x/3$.

Each triangle has three bundles, each carrying the probability measure given by its weights. Each corner involves two bundles and marks a subset of weight $a\in[0,h]$ in each to be exchanged. At a leaf use empty marks. A bundle has two marks, one at each end, with arbitrary overlap. We construct a measure of mass three on local outcomes. Its projected parity law at a corner depends only on the two marks there and is unchanged by the exchange.

Write $\rho=6/11=1/(2-h)$ and $\lambda=1-\rho=5/11$. Throughout, a density uses the product of the original bundle measures. Repeated selections are allowed. A pair on a bundle means two ordered labels, each contributing one copy, giving a double when the labels coincide.

## Odd part, mass two

Select one label on each bundle. At corner $e$ of size $a_e$ let $C_e$ be the two-bundle density obtained by first deciding marked versus unmarked with probabilities $a_e,1-a_e$ and then independently selecting both labels in that category. Thus $C_e$ is $1/a_e$ on marked/marked, $1/(1-a_e)$ on unmarked/unmarked and zero on mismatches. Omit impossible categories. Both one-dimensional marginals are the original measures.

For the third bundle opposite $e$, write $b,c$ for its mark sizes and $m_e$ for the number of its two marks containing the selected label. Use the following joint probability density, then multiply by two.
\[
 f=1+\frac1{3(2-h)}\sum_{e}(C_e-1)w_e,\qquad w_e=3(1-h)+b+c-m_e.
\]
Integrating out the opposite label preserves only the term of that corner. Its expectation of $w_e$ is $3(1-h)$. The resulting density is $\rho+\lambda C_e$, as desired.

To check nonnegativity let $A$ be the sum of the three corner sizes. Let $y,z$ count the marked/marked and unmarked/unmarked corners. The total number of marked incidences is $3+y-z$. Hence
\[
  3(2-h)f=2(3h-A)+y-z+\sum_e C_e w_e.
\]
All $w_e$ are nonnegative. If $z\ge2$, the bundle opposite each unmarked/unmarked corner is incident with another such corner, so $m_e\le1$ and $w_e\ge1$. Each such term pays at least one. With $z=1$ the sole term of this type is at least $1-(3h-A)/(1-a_e)$, by $m_e\le2$. The initial surplus $2(3h-A)$ covers its deficit. The case $z=0$ is immediate.

## Even part, mass one

A bundle is either empty for parity purposes, or active with a pair. The marginal density on active pairs will be $\rho$ on each bundle. Write $C=7/11$, $b_e=(1-a_e)^2$, and $z_i=(1-\mu_i(M_{i,e}\cup M_{i,f}))^2$ on bundle $i$ whose two marks are $M_{i,e},M_{i,f}$. Thus $z_i$ is the probability that a pair avoids both marks.

For a corner $e$ the desired two-active joint measure has two parts.
* With mass $\rho C b_e$ take independent pairs on its two bundles, each sampled conditionally on avoiding the mark at this corner.
* With mass $\rho (1-C)a_e^2$ take independent pairs on its two bundles, each sampled conditionally on both labels being in the mark at this corner. Omit this event for $a_e=0$.

These pairwise measures have a simultaneous realization. Put $z_*=\max_i z_i$ and
\[
 G=\rho(2C-1)z_*.
\]
Let $i$ attain $z_*$ and let $e$ be the opposite corner, between bundles $j,k$. Name the other corners $f$ between $i,j$ and $g$ between $i,k$. Set $a=a_e$, $b=a_f$, $c=a_g$. Put $s=\mu_j(M_{j,e}\setminus M_{j,f})$, $t=\mu_k(M_{k,e}\setminus M_{k,g})$, so that $z_j=(1-b-s)^2$ and $z_k=(1-c-t)^2$.

Make all three bundles active on the following masses.

1. On $G_0=\min(G,\rho C z_j z_k/b_e)$, choose independent pairs conditioned on avoiding both marks at each bundle.
2. On $G_1=G-G_0$, choose the same kind of pair at $i$, but at $j,k$ take pairs in the two differences of respective sizes $s,t$. In particular their labels are in the mark of $e$ and avoid the other mark at that bundle. All choices are conditionally independent.

Subtract each two-bundle projection of this combined measure from its desired two-active measure. Realize the remainders with just those two bundles active. Top up each individual active density to $\rho$ with only that bundle active. Assign the remaining probability to no active bundles. We check the three required nonnegativities.

First the triple mass fits into every pair prescription. At $f$ the first triple projection fits since $z_j/b_f\ge(4/5)^2$ and $C(4/5)^2>2C-1$. Likewise at $g$. At $e$ this follows by the definition of $G_0$. To fit the second projection at $e$, it suffices to show
\[
 (2C-1)z_i \le C\frac{z_jz_k}{(1-a)^2}+(1-C)\frac{s^2t^2}{a^2}. \tag{1}
\]
For $a=0$ use zero for the last term, in which case the claim follows from $z_jz_k/z_i\ge(1-h)^2$. For $a>0$ put $r=1-\max(b,c)$. Divide the right side by $z_i$ and use $z_i\le r^2$. It is bounded below by
\[
 \frac1{r^2}\left( C\frac{(r-s)^2(r-t)^2}{(1-a)^2}+(1-C)\frac{s^2t^2}{a^2}\right).
\]
This decreases in each of $s,t$ on $[0,a]$, since $C(1-2h)^3>(1-C)h$. Replace both by $a$. The resulting expression increases in $r$ and decreases in $a$. By differentiation the two tests are
\[
 C(r-a)^3(r+a)/(1-a)^2\ge(1-C)a^2,\quad
 C(r-a)^3(2-r-a)/(1-a)^3\ge(1-C)a.
\]
Both follow from $r-a\ge2/3$, $r+a\ge5/6$, $2-r-a\ge5/6$, $a\le1/6$. Thus its minimum is at $r=5/6,a=1/6$ and equals $C(4/5)^4+(1-C)/25=1892/6875>2C-1=1875/6875$. This proves (1), hence $G_1\le\rho(1-C)s^2t^2/a^2$. At $f$ the second projection fits as well, because $G_1\le\rho(1-C)s^2\le\rho C z_i s^2/b_f$ by $z_i/b_f\ge(4/5)^2$. The argument at $g$ is identical. The two triple projections at any one corner have disjoint supports, and a zero denominator is never needed for positive mass.

Next, at a particular bundle each adjacent corner charges the marginal active density $\rho C$ on pairs entirely outside its mark, $\rho(1-C)$ on pairs entirely inside, and zero otherwise. When both charges are positive and one is of each kind their sum is exactly $\rho$. When both are outside, the subtraction at $i$ is $G/z_i=\rho(2C-1)$. At $j,k$, $G_0$ suffices because $G\ge\rho(2C-1)\max(z_j,z_k)$ and $C\min(z_j,z_k)/b_e\ge C(4/5)^2>2C-1$. When both are inside the sum is at most $\rho$.

Finally, normalization requires $G\le1-3\rho+\rho\sum_e(C b_e+(1-C)a_e^2)$. Since $z_*\le(1-a_{\min})^2$, it suffices to check the endpoint where every size is $h$. Indeed both $C(1-t)^2+(1-C)t^2$ and $(1-C)((1-t)^2+t^2)$ are decreasing on this interval. At the endpoint the slack divided by $\rho$ is $C(1-2h-2h^2)-3h+4h^2=0$.

## Projection and loads

Ignoring doubles placed only to fill blanks, inspect the two-bundle projection. The cases of two active pairs are invariant because both pairs avoid both moved parts at their corner, or both pairs lie wholly in them and exchange places. A single pair wholly in a mark moves to the other bundle, with the same residual density by symmetry. A single pair with exactly one marked label has ordered density $\rho$ and can have the two orders. Its image is a singleton/singleton mask with just one mark, of density $2\rho$ in the odd part. The reverse comparison is identical. Two marked singleton labels exchange positions and two unmarked ones stay fixed. This establishes invariance including any repeated labels by projecting formal multiplicities to parity.

Fill each inactive bundle with a double on one independent label drawn from its original measure. The total expected use in the mass-three law is $2+2\rho+2(1-\rho)=4$, distributed proportionally to the edge weights. Thus each link gets mean exactly $4x_e/3$. Every bundle is present. The usual conditional gluing and parity argument applies whenever the local realization is valid.
