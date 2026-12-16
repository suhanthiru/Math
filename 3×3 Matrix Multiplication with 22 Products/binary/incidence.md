# Incidence restrictions at equality

The proof extends the [truncated rank inequality](missing.md). Its linear algebra works over every field. The class counts and the W application at the end use only $\mathbb F_2$.

## Orientation lemma

Let the first mode be projected by $p=e_{00}$, let $n\ge3$, and suppose that the minimum-rank lifts satisfy
$$
 \sum_i\min(\operatorname{rank}A_i,n-1)=n(n^2-1).
$$
Put $E=e_0^\perp$ in the coordinate pairing. Call $J$ the indices of the invertible minimum lifts. Write $\beta_i=e_0^T B_i$ and $\gamma_i=C_i e_0$, viewing the other two factors in trace order.

Use these rules to mark some indices with a column or row label.

* A rank-$(n-1)$ lift with $e_0$ in its column space is a column index. A rank-$(n-1)$ lift with $e_0$ in its row space is a row index. These conditions are disjoint by (5) of the preceding proof.
* Choose **any** basis of the $\beta_j$ on $J$, with index set $P$. Give the indices in $P$ a row label and those in $J\setminus P$ a column label.

Then the following hold.

1. The $\gamma_j$ on $J\setminus P$ form a basis of the $\gamma_j$ on $J$. In particular the two ranks sum to $|J|$.
2. There are at most **two** column indices. Their hyperplanes $H_i=A_i E$ contain $e_0$ and are distinct. The row indices satisfy the same assertions with $A_i^T E$.
3. If there are two column indices, every $s$ outside their set and outside $P$ for which $\dim A_s E=n-1$ has $\gamma_s=0$. In addition, $C_s H_i$ lies in a fixed line for each column index $i$. In particular $\operatorname{rank} C_s\le2$ in that case. For two row indices, exchange $P$ with $J\setminus P$, transpose all matrices and exchange $B$ and $C$.

## Proof

We use the factorization $A_s=L_s R_s^T$, the maps $X_0,X_1,Y_1,\pi$ and the identity
$$
 v=Y_1^T X_1 v\quad (v\in\ker X_0\cap\ker\pi)
$$
from (2) in the [preceding proof](missing.md). On $J$ the factors are $L_s=A_s,\ R_s=I$. For any $s$ with $\dim A_s E=n-1$, the map $R_s^T$ is injective on $E$.

We construct one matrix $D_i$ per column index. Its first row vanishes. For $i\notin J$, take $D_i=B_i$, whose first row vanishes by (5). For every $u\in H_i$ take $v$ supported at block $i$ with $L_i v_i=u$. Then $v$ is in the indicated kernel. The map $A_i$ is injective on $E$ since its kernel is a line outside $E$ (the row space omits $e_0$). Thus $H_i$ is its full column space, containing $e_0$.

For $i\in J\setminus P$ use the unique relation $\sum_{j\in J}\lambda_j\beta_j=0$ with $\lambda_i=1$ and all other free coordinates zero. Take $D_i=\sum_{j\in J}\lambda_j B_j$. In this case $H_i=\ker(e_0^T A_i^{-1})$ contains $e_0$ by minimum rank of the lift. For $u\in H_i$ take $v$ with blocks $\lambda_j A_j^{-1}u$ on $J$ and zero elsewhere. Then $X_0v=0$. All the free coordinates of $\pi v$ vanish, so $\pi v=0$ by injectivity on those coordinates, proved before (4) in the preceding proof.

In both cases, $X_1v$ consists of the entries of $u\otimes D_i$ for row indices of $D_i$ other than zero. Thus $v_s=R_s^TD_i C_s u$ at every $s$. In particular, on $H_i$,
$$
 A_i D_i C_i u=u,\qquad
 D_i C_s u=0\quad(s\notin P\cup\{i\},\ \dim A_s E=n-1).
 \tag{1}
$$
For the second equality use $v_s=0$, the zero row of $D_i$, and injectivity of $R_s^T$ on $E$. The first equality forces $D_i$ to have rank $n-1$. Moreover, for all column indices $j$,
$$
 D_i\gamma_i\ne0,\qquad D_i\gamma_j=0\quad(j\ne i).
$$
The $\gamma_i$ at the column indices are independent. Since $\ker D_i$ is a line it can contain at most one other member of this independent set. Hence there are at most two column indices. If two hyperplanes were equal, (1) would place the $(n-1)$-dimensional image $C_j H_j$ in $\ker D_i$, impossible since $n\ge3$. If two column indices occur, their kernel lines are distinct because each contains the other's $\gamma$ but omits its own. Applying (1) at $e_0$ now gives assertion 3. To see the bound two on the rank of $C_s$, restrict it to any $H_i$, which has codimension one.

Independence of the $\gamma_i$ on the free indices combined with the spanning property in the [disjoint bases argument](missing.md) proves assertion 1. We can now apply the column argument to the transposed problem taking those free indices as its basis. This proves the row assertions for the chosen labels.

## Consequences for a binary collision

If a quotient by a rank-one center in $3\times3$ multiplication has 21 products and just three high cosets, the equality hypothesis holds. Each high coset has one of the following types.

| Class | Possible labels | How to read the label |
|---|---|---|
| 481 | fixed column or fixed row | Exactly one of $A_i E,A_i^T E$ is a plane through $e_0$ |
| 482 | one of the two | Both are planes through $e_0$ |
| 483 | neither | Both are planes omitting $e_0$ |

Here the class-479 possibility was excluded in (5) and 484 has quotient rank 21. The displayed planes depend only on the coset. High cosets are distinct since four occurrences on such a line have already been excluded. When the transverse term is of class 483 and either neighboring center has rank one, $\beta_s,\gamma_s$ are both nonzero by the last part of [the missing-point proof](missing.md). Hence there can be **at most one label of each kind**. The same conclusion holds whenever some class-483 term has both vectors nonzero.

### Replaying the count

[h3geo.rs](h3geo.rs) takes the 72, 36, 96 high cosets of classes 481, 482, 483 and enumerates unordered triples. It uses the quotient table with the earlier promotions through 468 and 484. A flat of quotient rank bound 20 or more cannot contain two selected points, and a flat of bound 19 or more cannot contain three. Keep one representative under the 1,152-element stabilizer of $e_{00}$. [h3side.py](h3side.py) enumerates all choices of labels at 482, a relaxation since no neighboring matrices are prescribed. The counts describe a necessary screen and do not certify completion of any of the surviving triples.

| High triple | Initial | No valid labeling | Further exclusions for a transverse 483 with a rank-one neighbor |
|---|---:|---:|---:|
| 481, 481, 481 | 95 | 59 | — |
| 481, 481, 482 | 129 | 44 | — |
| 481, 481, 483 | 233 | 36 | 77 |
| 481, 482, 482 | 69 | 8 | — |
| 481, 482, 483 | 215 | 0 | 0 |
| 481, 483, 483 | 317 | 0 | 0 |
| 482, 482, 482 | 18 | 1 | — |
| 482, 482, 483 | 64 | 0 | 0 |
| 482, 483, 483 | 175 | 0 | 0 |
| 483, 483, 483 | 154 | 0 | 0 |
| Total | 1,469 | 148 | 77 |

Run the following from this folder using Python with assertions enabled. The optional catalogue check requires the same input as [h3check.py](h3check.py). All 46,631 equality examples in that control pass the general labeling constraint.
~~~
python -B incert.py
python -B h3side.py --catalogue
~~~

