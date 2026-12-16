# A truncated rank inequality for a missing row segment

The theorem here is valid **over an arbitrary field**. It is an application of the split flattening used in [the December paper, §3](https://arxiv.org/html/2612.19539v1). No quotient ranks or finite classifications enter the proof.

## Statement

Consider the trace tensor $T=\sum e_{ij}\otimes e_{jk}\otimes e_{ki}$ with $0\le i,j,k<n$, $n\ge2$. Quotient its first factor by a subspace $U=\{u v^T:u\in D\}$ for a fixed nonzero $v$ and a space $D$ of dimension $d\ge1$. One may instead fix the left factor and let the right factor vary by transposing and exchanging the other modes.

In **every** decomposition of $T_U$ into products $\bar A_t\otimes B_t\otimes C_t$, choose arbitrary lifts $A_t$ of the first factors. Then
$$
\sum_t \min(\operatorname{rank} A_t,n-1)\ \ge\ n(n^2-d).
\tag{1}
$$
One can minimize the matrix rank of each lift separately. The bound remains true for a smaller quotient subspace contained in $U$ by projecting further and discarding zero factors.

For $n=3$, call a nonzero coset *low* if it contains a rank-one matrix and *high* otherwise. A length-$r$ decomposition of this quotient with nonzero products has at least $27-3d-r$ high factors, counted with multiplicity. Over $\mathbb F_2$ a repeated rank-one point $p$ in a length-23 expansion gives $d=1$ and $r=21$. Thus **at least three of the other 21 factors must be high modulo $p$**. This applies whether or not the repeated point is a center of $W$. For a 22-term decomposition over $\mathbb Q$ or $\mathbb C$, at any rank-one point used $m$ times at least $2+m$ of the remaining factors must be high modulo that point.

## Proof

Take $v=e_0$ by changing coordinates in the ordinary matrix multiplication. For each $t$ choose a full rank factorization $A_t=L_t R_t^T$ with $r_t$ columns in each matrix. Use $L_t=A_t,R_t=I$ at the invertible indices $J$. Write $k=|J|$ and $m=\sum_t r_t$. Arrange the lifted tensor into a matrix $K$ with row indices $(i,j'k')$ and column indices $(j,k''i')$. It factors as
$$
 K=XY^T,\qquad
 X=[L_t\otimes b_t]_t,\qquad Y=[R_t\otimes c_t]_t ,
$$
where $b_t,c_t$ are the vectorizations of $B_t,C_t$ and the column space used in between is $F^m=\bigoplus_t F^{r_t}$.

Partition the rows according to $j'=0$ or $j'\ne0$ and the columns according to $j=0$ or $j\ne0$. With compatible orders on the remaining indices, the unmodified tensor is the identity matrix. In $K$ the possible change is confined to the columns with $j=0$, and in the $i$ coordinate to $D$. Thus
$$
 K=\begin{pmatrix}K_{00}&0\\ K_{10}&I_{n^2(n-1)}\end{pmatrix}.
$$
After projecting the rows of $K_{00}$ by $D$ it is still the full quotient map of rank $n(n-d)$. Write $X_0$ for the first block of rows of $X$, and $Y_1$ for the second block of rows of $Y$. It follows that
$$
 \operatorname{im}Y_1^T \subseteq\ker X_0,\qquad
 \dim\operatorname{im}Y_1^T=n^2(n-1).
$$

For each $t\in J$ put $\beta_t=(B_t)_{0,*}$, and let $s$ be the dimension of their span. The columns of $X_0$ belonging to $J$ span $F^n\otimes\langle\beta_t:t\in J\rangle$. In particular they contain $D\otimes\langle\beta_t:t\in J\rangle$, of dimension $ds$. The quotient of the column space by projection away from $D$ already has dimension $n(n-d)$. Hence
$$
 \operatorname{rank}X_0\ge n(n-d)+ds.
$$

Let $\pi:F^m\longrightarrow F^J$ take the zeroth coordinate in each invertible block. It vanishes on $\operatorname{im}Y_1^T$ since $R_t=I$ there. On the other hand, if $\lambda\in F^J$ is any relation $\sum_{t\in J}\lambda_t\beta_t=0$ and $u\in F^n$, the vector with blocks $A_t^{-1}u\,\lambda_t$ on $J$ and zero elsewhere belongs to $\ker X_0$. Its image under $\pi$ is
$$
 \big((e_0^T A_t^{-1}u)\lambda_t\big)_{t\in J}.
$$
Choose $k-s$ coordinate positions giving an isomorphism of the relation space onto $F^{k-s}$, by taking pivot columns in a basis of relations. For each pivot $t$ choose a relation equal to the corresponding unit vector on the pivot positions and choose $u=A_t e_0$. These $k-s$ images are independent, by restriction to the pivots. The choices of $u$ are separate and work even over the field of two elements. Therefore
$$
 \dim\ker X_0\ge n^2(n-1)+k-s .
$$
Adding the two inequalities gives $m\ge n(n^2-d)+k+(d-1)s$. Since $m-k$ is the left side of (1), this proves (1) and gives an additional term $(d-1)s$ on its right for the chosen lifts.

## An equality test at a point

Suppose $d=1$ with $D=\langle e_0\rangle$, and equality holds in (1). Both dimension bounds in the proof must be equalities. In particular
$$
 \ker X_0\cap\ker\pi=\operatorname{im}Y_1^T.
\tag{2}
$$
If there are **no invertible lifts among the chosen representatives**, this reduces to $\ker X_0=\operatorname{im}Y_1^T$. The matrix $K_{00}$ is then of rank $n(n-1)$. Indeed, the last $n^2(n-1)$ columns of $K$ are independent, and $K$ has rank at most $m=n^3-n$. The block of $K_{00}$ that maps the coordinate $i'=0$ to $i=0$ is zero, because the other $i$ coordinates coincide with the identity. In this case each $t$ with $e_0$ in the column space of $A_t$ satisfies $(B_t)_{0,*}=0$. To see this, a nonzero such row would add one to the lower bound $n(n-1)$ on the rank of $X_0$. Dually each $t$ with $e_0$ in the row space of $A_t$ has $(C_t)_{*,0}=0$.

For $n=3$ over the binary field there are ordinary length-23 decompositions meeting the three-high bound. [h3point.json](h3point.json) gives explicit examples with repeated $e_{00}$. Use [h3verify.py](h3verify.py) to verify the examples independently of the original catalogue. [h3check.py](h3check.py) checks every repeated rank-one point in the supplied catalogue and regenerates the examples. Occurrences in the catalogue are search evidence only. In particular, equality is **not** an assertion that the central tangent lifts.

