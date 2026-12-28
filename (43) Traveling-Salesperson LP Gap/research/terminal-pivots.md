# How a pivot's omission probability can depend on its weight

Research note, 28 December 2026. Consider the [partial-cycle test](local-angles.md) with $\mathbb E O=8x/9$ on a trivalent tight tree. At an internal edge suppose the two partitions into groups of weight one are
$$
 (A,B)=(\{x\}\cup I,\{y\}\cup J),\qquad
 (H,K)=(\{y\}\cup I,\{x\}\cup J),
$$
where the pivots $x,y$ are single physical links of weight $0<t\le1/2$. At a tie include the diagonal specified with the instance. An **end edge** here means an internal edge with at least one endpoint adjacent to a leaf.

Use masses in units of $1/9$. Active rows have total mass six and each group's inactive pairs have total mass one. The omission probability of $x$ in $A$ is the mass of pairs wholly in $I$. This is also the omission probability of $y$ in $H$, since the same pair distribution must be seen from each side. These statements allow repeated copies.

**Two results.**

1. Suppose one function $p(t)$ prescribes both omission probabilities on every specified end edge, on all instances of this form. Even when every angle has at most three physical links and all exchanges use singleton pivots of weight at most a half, the function must satisfy
$$
              p(t)\le F(1-2t).
$$
Here $F(u)$ is the probability that **two correlated uniform binary numbers** are both below $u$, with independent bit pairs across positions and the two bits at each position equal with probability $2/3$. The equality function satisfies all the scalar constraints derived in the first part. Its universal realizability by actual arrays is open here.
2. A single 15-city **extreme point** in thirds makes it impossible to use one number on all its exchanges of weight $1/3$. If all the end edges use the same number, then it is at most $1/6$, and an interior omission must be at least $1/3$. The [thirds construction](third-weights.md) achieves both values on this point. This explains the need to distinguish some interior edges. It is an obstruction to a simplified construction, not to the metric inequality.

## Basic identities and realizations

At one node denote the active mass selecting labels $i,j$ of different groups by $K(i,j)$. If an inactive pair in $A$ has two copies of $x$ with mass $d_x$, the active incidence of $x$ is $8t-1+p(t)-d_x$. The active mass selecting $x$ and some member of $J$ is at most $1-p(t)$ because these pairs are inactive in the remote group. In fact it equals $1-p(t)-d_x$. Hence
$$
                       K(x,y)=8t-2+2p(t).                              \tag{1}
$$
We only use this identity on edges with the common prescription.

The configurations below specify a central node by three groups $A,B,C$ of links of total weight one each. Its arms $AB,BC,CA$ carry the indicated two groups. To make a specified exchange on an arm, add a node at the arm, send each of the two new groups in its own outward direction, and join the outward directions by a fresh group of weight one. Unless another exchange is requested, finish both directions at leaves and take a single fresh unit. For one further exchange, divide the fresh group into the required pivot and its complement. Use the pivot to exchange with the specified link of the continuing group, and finish with a unit. These operations give three groups of weight one at each new node. No fresh link coincides with an older link. In the descriptions any residual weight without a name in a group is a single link.

## Reflection

Take $t+s=1/2$ with $t,s>0$. Use
$$
     A=(x_t,a_{1/2},r_s),\quad B=(y_t,b_{1/2},l_s),\quad
     C=(c_{1/2},d_{1/2}),
$$
where subscripts give weights. On $AB$ exchange $x,y$. On $AC$ exchange $a,c$, then in the group $(x,c,r)$ exchange $r$ with a fresh pivot. On $BC$ exchange $b,d$, then in $(y,d,l)$ exchange $l$.

In an active row containing $x,y$ the choice from $C$ is $c$ or $d$. But $K(x,c)\le p(s)$ because such a pair is inactive in $(x,c,r)$ and omits $r$. Likewise $K(y,d)\le p(s)$. By (1),
$$
                 8t-2+2p(t)\le2p(s).
$$
Interchanging $t,s$ gives the reverse inequality after rearrangement. Thus
$$
                     p(t)-p(1/2-t)=1-4t.                               \tag{2}
$$

## One changing group

For $1/4\le t\le1/2$, let $w=1-2t$. Use
$$
 A=(x_t,a_t,r_w),\qquad B=(y_t,b_{1-t}),\qquad C=(z_t,c_{1-t}).
$$
Exchange $x,y$ on $AB$, $y,z$ on $BC$, and $a,z$ on $AC$. If $w>0$, exchange $r$ once more in $(x,z,r)$. For $w=0$ omit $r$ and this last exchange.

An active row selecting $y,z$ either uses a member of $A$ different from $x$, costing mass at most $1-p(t)$ by the remote pair bound on $AB$, or uses $x$. The latter mass is at most $p(w)$ by the additional exchange. For $w=0$, use $K(x,z)\le1-p(t)$ instead. This gives $2+2p(1/2)\le2-2p(1/2)$ at $t=1/2$, so $p(1/2)=0$. For $t<1/2$ it gives
$$
                 3p(t)\le3-8t+p(1-2t).                                \tag{3}
$$
In particular $p(1/3)\le1/6$. This last conclusion uses just the one seven-city instance at $t=1/3$, with no assumption about other weights or other instances.

## Solving the scalar bounds

Set $p(0)=1$ and $U(u)=p((1-u)/2)$. Equations (2) and (3) are
$$
 U(u)-U(1-u)=2u-1,\qquad 3U(u)\le U(2u)\quad(0\le u\le1/2),
$$
with the reflection identity holding on the full interval. Therefore
$$
 U(u)\le\begin{cases}
             U(2u)/3 & u\le1/2,\\
             (2u+U(2u-1))/3 & u\ge1/2.
           \end{cases}
$$
There is a pointwise largest bounded solution of these constraints. Generate the two binary strings using independent pairs with probabilities $1/3,1/6,1/6,1/3$ on $00,01,10,11$. Each string gives a uniform number. Their joint lower-square probability $F(u)$ obeys reflection by complementing both strings, and obeys both last recursions with equality by conditioning on the first bits. Iterating the inequality for $U-F$ leaves a remainder bounded above by $3^{-k}$ after $k$ steps. Hence $U\le F$. This argument uses no regularity assumption on $p$.

Examples are $F(1/2)=1/3$, $F(1/3)=1/6$, $F(1/4)=1/9$ and $F(1/5)=3/40$. In particular $F(2^{-k})=3^{-k}$. At rational arguments one may sum the eventually periodic recurrence exactly.

## Two changing groups on both sides

Use all named pivots and the other named single letters in the triples below with weight $1/3$. The residual links $c,d$ have weight $2/3$. Start with two nodes sharing an edge, whose groups are
$$
\begin{array}{c|ccc}
 \text{left} & A=(x,a_1,a_2)&B=(y,b_1,b_2)&C=(z,c)\\
 \text{right}& H=(y,a_1,a_2)&K=(x,b_1,b_2)&D=(w,d).
\end{array}
$$
Install the following outer arms.

| Arm | Exchange | Further exchange |
|---|---|---|
| $AC$ | $a_1,z$ | $x$ in $(x,a_2,z)$ |
| $BC$ | $b_1,z$ | none |
| $HD$ | $a_1,w$ | $y$ in $(y,a_2,w)$ |
| $KD$ | $b_2,w$ | none |

Let $p$ be the common end-edge omission probability and $b$ the mass of pairs inside $\{a_1,a_2\}$ on the central edge. In an active row on the left selecting $a_2,b_1$, either $C$ selects $z$, with mass at most $p$ by the further exchange of $x$, or $C$ selects something else, with mass at most $1-p$ by $BC$. Thus $K(a_2,b_1)\le1$. On the right exactly the same argument gives $K(a_2,b_2)\le1$. Both pairs cross the central edge in the same interface distribution.

On the left the inactive incidence of $a_2$ is at most $b+p$, by counting pairs omitting $x$ and pairs omitting $a_1$. A double of $a_2$ is counted twice. The active pair $a_2,y$ has mass at most $p$ by the remote omission of $a_1$ in $H$. Adding up gives
$$
               8/3-b-p\le 1+1+p,\qquad b\ge2/3-2p.                  \tag{4}
$$

## One extreme point

Join this ten-leaf configuration to the seven-leaf one with $t=1/3$. The following specifies the splice, including the names that fix its weights. On the ten-leaf side let $i$ be the fresh third exchanged with $x$ on $AC$ and let $u$ be the unit added at this last exchange. Remove the leaf carrying $a_2,z,i,u$. On the seven-leaf side remove the leaf carrying $r,y,a$ and the fresh unit on $AB$. Identify the two dangling tree directions into one edge and concatenate links in the displayed order. Both partitions separate the unit from the three thirds, so the splice is aligned. Each previously used end edge still has a leaf at one end's node.

All physical weights are thirds, two thirds or units. The [exact checker](check_terminal_pivots.py) builds this tree and these 26 links. All 27 tree loads equal two and the tree path matrix has column rank 26. This certifies extremality, since the child groups also give every subtour inequality. Indeed, root the tree at a leaf and independently choose one link between each pair of child subtrees with probabilities given by their weights, which sum to one. These links form a tree on the other leaves by induction. A nonempty set of k leaves avoiding the root therefore has expected internal weight at most k−1. The degree equations give cut weight at least two, and complements handle sets containing the root. At this **one point**, (3) gives $p\le1/6$ and (4) gives $b\ge1/3$. Uniform omission on the selected singleton exchanges is impossible even if the common number may be chosen separately for each input.

The checker tests the arm realizations and the scalar equations at 277 rational arguments. On both the ten-leaf piece and the joined point it builds the [648 rows](third-weights.md), verifies the masses on the two sides of each exchange, the final means, parity and connectivity after each root-group deletion. In particular the end omissions are $1/6$ and the indicated central omission is $1/3$ as claimed.

Run `python -B check_terminal_pivots.py` from this directory with assertions enabled.
