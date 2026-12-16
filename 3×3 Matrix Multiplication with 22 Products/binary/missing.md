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

## Neighboring factors at equality

**Lemma (arbitrary field, $n\ge3$).** Again take $U=\langle e_{00}\rangle$, assume equality in (1), and let $t\in J$. If $e_0^T A_t^{-1}e_0=0$, then
$$
 \operatorname{rank}B_t,\ \operatorname{rank}C_t\ \ge n-1 .
\tag{3}
$$
Equivalently the entire coset of $A_t$ consists of invertible matrices, by the rank-one determinant identity. No assumption on how many other invertible lifts there are is needed.

**Proof.** Put $\alpha_j=e_0^T A_j^{-1}$ and $\gamma_j=C_j e_0$ for $j\in J$. Let $H=\pi(\ker X_0)$. The proof of (1) shows that $H$ has dimension exactly $k-s$. Fix a subset of $s$ indices giving a basis of the $\beta_j$ and let $N$ be the complementary set of free indices. Projection from $H$ to coordinates $N$ is an isomorphism. Indeed, the $k-s$ vectors constructed in that proof project to the unit vectors on $N$. In particular $H$ is spanned by vectors $(\lambda_j\alpha_j u)_j$ with $\sum_j\lambda_j\beta_j=0$.

Suppose first that $\beta_t$ is in the span of the other $\beta_j$. Choose the basis omitting $t$ and let $\lambda$ be the relation with $\lambda_t=1$ and all other free coordinates zero. For every $u\in\ker\alpha_t$ use the vector $v$ from the proof of (1), with blocks $A_j^{-1}u\,\lambda_j$. Then $v\in\ker X_0$, and all free coordinates of $\pi v$ vanish. Hence $\pi v=0$. By (2), $v=Y_1^T w$, and the lower right identity block of $K$ fixes $w=X_1 v$, where $X_1$ is the remaining block of rows of $X$. Writing $B_\lambda=\sum_{j\in J}\lambda_j B_j$, we have $w_{jki}=u_i(B_\lambda)_{jk}$ for $j\ne0$ and row zero of $B_\lambda$ vanishes. Taking the $t$ block of $v=Y_1^Tw$ now gives
$$
 A_t^{-1}u=B_\lambda C_t u\qquad (u\in\ker\alpha_t).
\tag{4}
$$
In particular $C_t$ has rank at least $n-1$. If $\beta_t=0$, take $\lambda$ supported on $t$ alone. Then $B_t$ also has rank at least $n-1$. This paragraph works without the scalar hypothesis on $A_t^{-1}$.

It remains to deal with $\beta_t$ independent of the other $\beta_j$. Every relation has $\lambda_t=0$, hence every member of $H$ vanishes in coordinate $t$. For any column vector $z$ take $w$ supported at $j=i'=0$ with entries $z_{k''}$, and let $v=Y_0^T w$ using only the $j=0$ columns. We have
$$
 X_0 v=K_{00}w=e_0\otimes h
$$
for some $h$. The intersection of $\operatorname{im} X_0$ with $e_0\otimes F^n$ equals $e_0\otimes\langle\beta_j:j\in J\rangle$, by equality in the first dimension bound. Express $h=\sum_j d_j\beta_j$ and put $v'_j=d_j A_j^{-1}e_0$ on $J$ with zero blocks elsewhere. Then $v-v'\in\ker X_0$. Its projected $t$ coordinate is zero. This reads
$$
 \gamma_t^T z=d_t\alpha_t e_0=0 .
$$
Thus $\gamma_t=0$. Transposing the first mode and exchanging and transposing the last two modes gives the preceding zero-row case with $\gamma_t^T$ in place of $\beta_t$. Its conclusion bounds both ranks. Finally, when $\beta_t$ is dependent and $\gamma_t$ independent of the other $\gamma_j$, the same argument with the modes exchanged applies. When both are dependent, (4) and its transpose give the two bounds. This proves (3).

### A disjoint choice of bases

**Lemma (arbitrary field, $n\ge3$).** Continue to assume equality in (1) for $U=\langle e_{00}\rangle$ and choose **minimum-rank lifts of all terms**. Then for every $i\notin J$,
$$
 e_0\in\operatorname{col}(A_i)\ \Longrightarrow\
 \beta_i=0,\quad\gamma_i\notin\langle\gamma_j:j\in J\rangle ,
\tag{5}
$$
and the transpose statement holds for the row space. In particular, a noninvertible representative cannot have $e_0$ in both its row and column spaces.

**Proof.** For $j\in J$ one has $\alpha_j e_0=0$, since otherwise some $A_j+t e_{00}$ would be singular. In the preceding calculation with $v=Y_0^Tw$ and $v'$ we therefore have $\pi v'=0$ in all coordinates. Hence
$$
 \{(\gamma_j^Tz)_{j\in J}:z\in F^n\}\ \subseteq\ H.
$$
Choose a basis of the $\beta_j$ on indices $P\subseteq J$ and write $N=J\setminus P$. Projection to $N$ is injective on $H$. It follows that the $\gamma_j$ on $N$ span **all** the $\gamma_j$ on $J$. In particular the sum of the two span dimensions is at most $k$.

Take $i\notin J$ with $L_i w=e_0$. We have $e_0\otimes\beta_i\in\operatorname{im}X_0$, so the intersection calculation above puts $\beta_i$ in the span of the $\beta_j$ on $P$. Choose $d_j$ on $P$ with $\beta_i+\sum_{j\in P}d_j\beta_j=0$ and put $B_*=B_i+\sum_{j\in P}d_jB_j$. Use the vector $v$ with block $w$ at $i$, blocks $d_j A_j^{-1}e_0$ on $P$, and zeros elsewhere. It lies in $\ker X_0\cap\ker\pi$. Thus $v=Y_1^TX_1v$. At $j\in N$ this says $B_*\gamma_j=0$, whereas at $i$ it says $R_i^TB_*\gamma_i=w\ne0$. This proves the assertion on $\gamma_i$.

Finally, let $E$ denote the $i=i'=0$ subblock of $K_{00}$ in physical matrix indices. Its column space lies in the $\beta$ span on $J$ as above. Its row space lies in the $\gamma$ span on $J$ by transposition. Replacing $A_i$ by $A_i+e_{00}$ leaves its rank unchanged. Indeed the perturbation stays in its column space and minimality excludes a decrease. Thus $J$ and both spans stay the same. The change in $E$ is the outer product of $\beta_i$ with $\gamma_i$. Its row space can lie in the $\gamma$ span only if $\beta_i=0$. Transposition proves the row version and the two conclusions are incompatible at a common index. This proves (5).

**Consequences over $\mathbb F_2$.** In a 21-term quotient at a rank-one center with exactly three high factors, choose minimum-rank lifts. For each occurrence of class 482 both neighboring matrices have rank at least two by (3). Class 479 is impossible by (5). For class 481 precisely one of the row and column spaces contains $e_0$. Thus (5) and the next paragraph give the same lower bound of two on both neighboring ranks, even when there are class-482 cosets in the profile. The three representative pairs are $(1,10)$ for 479, $(1,20)$ for 481 and $(1,84)$ for 482. The distinguished rank-one point is unique on each such line. These deductions use no enumeration of successful class-479 profiles.

### Further consequences at a rank-one point

At equality in (1) with $d=1$ the following implications do not require that $J$ be empty.

* If $i\notin J$ and $\beta_i=0$ or $\gamma_i=0$, then $R_i^TB_i C_i L_i=I_{r_i}$. Indeed, when $\beta_i=0$ every vector supported in block $i$ belongs to the left side of (2). Take its image under $X_1$ and use $Y_1^T$ as in (4). This computes precisely the indicated block. Transpose for $\gamma_i=0$. For $i\in J$ the zero-row or zero-column case of (4) gives $\operatorname{rank}(B_i C_i)\ge n-1$.
* In the binary $3\times3$ case, put $i$ equal to the distinguished transverse term. If $ab=0$ or $ca=0$ as ordinary matrix products, then $bc\ne0$. If in addition $b$ or $c$ has matrix rank one, then $\bar x$ is low and $\operatorname{tr}(xbc)=1$ for **both** lifts. The preceding block identity gives the trace for the rank-one representative. Adding $a$ to $x$ does not change the trace under this hypothesis. These implications require only that the center $a$ have matrix rank one and that exactly three factors be high modulo $a$.
* In particular, with all three centers of rank one at equality, **at most one of $ab,bc,ca$ is zero**. Indeed any two zero edges contradict the implication at an endpoint of just one of them. If $ab=0$, the other two products are nonzero, both $\bar x$ and $\bar y$ are low, the traces of $xbc$ and $ayc$ are one, and the trace of $abz$ is zero. Thus the sum of the three traces vanishes in the binary field.

* With a rank-one center at equality and at least one rank-one neighbor, a high transverse coset must be of class 483, and then $ab$ and $ca$ are both nonzero. If either were zero the preceding trace argument would require a low transverse coset. For a class-478 transverse coset, either a column or a row space contains $e_0$ and (5) forces $ab=0$ or $ca=0$.
* In the special case of three rank-one centers, equality in all modes, and all three ordinary products $ab,bc,ca$ nonzero, **every direction line is class 480 or 483**. The other binary line classes through a rank-one point have just been excluded under these hypotheses.

