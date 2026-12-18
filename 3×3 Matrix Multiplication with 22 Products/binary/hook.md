# How many factors can lie in a rectangular block?

**Result.** Over any field, in any decomposition of $3\times3$ matrix multiplication of length $r\le23$, at most $r-16$ first factors can lie in $P\otimes Q$ for any two-dimensional subspaces $P,Q$ of the physical row and column spaces. The same holds in the other two modes. Thus the bound is seven in a binary W expansion and six in a proposed length-22 algorithm over $\mathbb Q$ or $\mathbb C$. This is a necessary condition on all such algorithms. It gives no contradiction for an algorithm respecting that condition.

For a two-by-two block the quotient considered below is the [binary class 250](classes.tsv) after a change of coordinates. Its dual support consists of the last row and the last column. The proof needs no classification of optimal quotients and no assumption about W.

## A general bound for lifting the last row and column

Let the ground field be arbitrary. In trace order take
$$
 T=\sum_{i=1}^m\sum_{j=1}^n\sum_{s=1}^k
 e_{ij}\otimes e_{js}\otimes e_{si}
 \ \in A\otimes B\otimes C,\qquad m,n\ge2.
$$
Write $D\subset A$ for the first $(m-1)$ rows and $(n-1)$ columns together, meaning the rectangular block supported on $i<m,j<n$. The quotient $A/D$ retains the last column $x$ and last row $y$ with common last entry $\lambda$. Denote by $L$ the directions on the last column alone with $\lambda=0$ and by $R$ those on the last row alone with $\lambda=0$. Let $B_*$ be the last row space of $B$, and $C_*$ the last column space of $C$, both of dimension $k$. For $b\in B,c\in C$ write $b',c'$ for their images modulo these spaces. Use $R_{\mathbb F}(m,n,k)$ for ordinary tensor rank in these dimensions.

**Lemma.** The tensor modulo $D$ has rank $k(m+n-1)$. For any minimum decomposition of this quotient and **arbitrary** coefficients $d_i\in D$,
$$
 \operatorname{rank}\left(\sum_i d_i\otimes b_i'\otimes c_i'\right)
 \ \le\ \left\lfloor k^2/4\right\rfloor .
 \tag{1}
$$
In particular, if exactly $k(m+n-1)$ products of a full list lie outside $D$ in their first factors, the total length must be at least
$$
 k(m+n-1)+ R_{\mathbb F}(m-1,n-1,k)-\lfloor k^2/4\rfloor .
 \tag{2}
$$

### First compression

Let $a_i=(x_i,y_i)$ denote a first factor in the quotient. In the span of $a_i\otimes c_i$, the kernel of projecting $a_i$ to $x_i$ contains $R\otimes C_*$, by contracting against the first $n-1$ rows of $B$. The image has dimension at least $mk$. Indeed a basis chosen from its simple generators expresses the last-column tensor, whose flattening in $C$ has rank $mk$. This proves the lower bound $k(n-1)+mk$. The displayed sum defining $T$ gives the matching upper bound by retaining just the indicated entries. Hence in a minimum list the kernel is exactly $R\otimes C_*$ and the image has dimension $mk$. Exchanging the two sides, the kernel on the span of $a_i\otimes b_i$ under projection to $y_i$ is $L\otimes B_*$ and the image has dimension $nk$. In particular $x_i=0$ implies $c_i\in C_*$ and $y_i=0$ implies $b_i\in B_*$. Also the $b_i\otimes c_i$ are independent by minimality.

Choose $mk$ of the nonzero $x_i\otimes c_i$ as a basis of the image. Their $c_i$ form a basis of $C$ by the same flattening rank. Group this basis by the projective direction $u=[x_i]$, obtaining
$$
 C=\bigoplus_u C_u .
$$
For **every** product with $x_i\ne0$ we have $c_i\in C_{[x_i]}$. In fact, expanding $x_i\otimes c_i$ in the chosen basis and comparing coefficients in the basis of $C$, each nonzero coefficient must use a first factor proportional to $x_i$. Likewise
$$
 B=\bigoplus_v B_v,\qquad b_i\in B_{[y_i]}\quad(y_i\ne0).
$$

Choose representatives for the directions, normalizing the last coordinate to one when possible. If $x_i=\alpha_i u$, put
$$
 M_u=\sum_{[x_i]=u}\alpha_i b_i\otimes c_i .
$$
Then $M_u\in B_*\otimes C_u$, since projection of the last-column tensor onto $C_u$ gives $u\otimes M_u$. Its matrix rank is exactly $\dim C_u$. The sum of these ranks is at least the last-column flattening rank $mk$ and at most $\sum_u\dim C_u=mk$. Similarly each row group gives a matrix in $B_v\otimes C_*$ of rank $\dim B_v$.

The corner contraction $\lambda$ gives the identity pairing between $B_*$ and $C_*$. Thus $B_*$ is contained in the sum of the $B_v$ indexed by directions with last coordinate one. Likewise for $C_*$. Consider $u$ with last coordinate zero. In $M_u$ the terms with $y_i=0$ already have second factor in $B_*$. The sum from $y_i\ne0$ must then be in $B_*\otimes C_u$, but these $y_i$ have last coordinate zero. Directness forces that sum to vanish. Since the $b_i\otimes c_i$ are independent there are no such terms. Hence each term at $\lambda=0$ is confined to $L$ or to $R$. In either case it contributes zero to (1). Moreover there are exactly $\dim C_u$ terms for each last-column direction $u$ with last coordinate zero. Otherwise the common first direction permits replacing them by a shorter matrix decomposition of $M_u$. The corresponding row counts are $\dim B_v$.

### The cells with last coordinate one

From now on index $u,v$ only by directions with last coordinate one. Rescale each term so that $\lambda_i=1$, absorbing the scalar in its other factors and adjusting $d_i$ if necessary. Terms in a cell $(u,v)$ have exactly the same first factor. If their number is $r_{uv}$, the two lists of factors inside the cell are each independent. Counting the terms left from the preceding step gives
$$
 N=\sum_{u,v}r_{uv}=\sum_u\dim C_u+\sum_v\dim B_v-k.
 \tag{3}
$$

Put $K=C_*$ and identify $B_*=K^*$ by the corner pairing. The projections $K\to C_u$ and $K^*\to B_v$ are surjective. For instance projecting the corner contraction on $C_u$ gives $M_u$, of rank $\dim C_u$. By duality we can therefore identify $C_u^*$ with a subspace $U_u\subset K^*$ and $B_v^*$ with a subspace $V_v\subset K$. Their respective sums are all of $K^*$ and $K$. This follows from injectivity of the original inclusions of the corner spaces into the direct sums.

Let $U^+=\bigoplus_u U_u$, $V^+=\bigoplus_v V_v$, with summation maps $\sigma_U,\sigma_V$ to $K^*,K$ and relation spaces $D_U,D_V$ equal to the respective kernels. Define $H_{U,u}$ to be the image of $D_U$ in $U_u$, so
$$
 H_{U,u}=U_u\cap\sum_{w\ne u}U_w,\qquad H_U=\sum_u H_{U,u}\subseteq K^* .
$$
Use the analogous notation for $V$. The image $H_{U,u}$ consists precisely of the restrictions to $C_u$ of the linear functionals on $C$ vanishing on $C_*$. Indeed the relation condition is vanishing on $K$ and the groups with last coordinate zero can be given zero coefficients. The analogous observation applies to $B_v$.

Use a coordinate space $W_{uv}=\mathbb F^{r_{uv}}$ for each cell and $W=\bigoplus_{u,v}W_{uv}$. Evaluation on the $c_i$ and $b_i$ defines maps
$$
 P:U^+\longrightarrow W,\qquad Q:V^+\longrightarrow W^* .
$$
The cell maps $P_{uv}:U_u\to W_{uv}$ and $Q_{uv}:V_v\to W_{uv}^*$ are surjective by independence in the cell. Both $P$ and $Q$ are injective because the groups span their respective spaces. The corner contraction says
$$
 \langle P(s),Q(t)\rangle=\langle\sigma_U(s),\sigma_V(t)\rangle .
$$
In particular the cell pairing is the ordinary pairing of $U_u,V_v$. Dimension equality (3) gives
$$
 P(D_U)=Q(V^+)^\perp,\qquad Q(D_V)=P(U^+)^\perp .
 \tag{4}
$$

### Separating the dependencies

The first annihilator in (4) is a direct sum by $v$. Projecting any $P(s)$ for $s\in D_U$ onto the cells with fixed $v$ still gives an element of $P(D_U)$. The resulting component at $u$ must annihilate each $V_{v'}$ for $v'\ne v$, by the cell pairing. Define
$$
 E_v=H_U\cap\left(\sum_{v'\ne v}V_{v'}\right)^\perp,\qquad
 F_u=H_V\cap\left(\sum_{u'\ne u}U_{u'}\right)^\perp .
$$
Summing the projections and using injectivity of $P$, each $H_{U,u}$ is a sum of components in the $E_v$. The $E_v$ are independent since the $V_v$ span $K$. Indeed in a relation among the components, testing on $V_v$ leaves only the $v$ component, which then vanishes on all of $K$. Consequently
$$
 H_U=\bigoplus_v E_v,\qquad H_V=\bigoplus_u F_u .
$$
Every $E_v$ annihilates $H_V$. It annihilates $V_{v'}$ for $v'\ne v$, and $H_{V,v}$ is contained in their sum. This proves $\dim H_U+\dim H_V\le k$.

On cell $(u,v)$ the span of the $c_i'$ has dimension $\dim P_{uv}(H_{U,u})$, by the restriction description above. Only the component in $E_v$ can contribute. For the other components the cell pairing is zero against $V_v$, and $Q_{uv}$ is surjective. Thus the dimension is at most $\dim E_v$. Likewise the span of the $b_i'$ has dimension at most $\dim F_u$. Expanding in bases of these two spans, the contribution of this cell to (1) has tensor rank at most $\dim E_v\dim F_u$, even with arbitrary first coefficients. Summing over the cells gives the bound
$$
 \dim H_U\dim H_V\le\lfloor k^2/4\rfloor.
$$
The full tensor restricted to the rectangular block in $A$ and projected by $B_*,C_*$ is precisely the smaller matrix multiplication tensor. Its exterior contribution has rank bounded by (1), and each interior term contributes at most one. This gives (2).

## Consequences

For $m=n=k=3$ the lower bound with fifteen exterior products is $15+11-2=24$. The rank-eleven input over arbitrary fields is [Alekseyev's theorem](https://doi.org/10.1016/0196-6774(85)90019-7), also discussed for bilinear rank in [Bläser's survey](https://theoryofcomputing.org/articles/gs005/gs005.pdf). Over the binary field the lower bound also follows from the entry for slot 87. Thus any list of length at most 23 has at least sixteen exterior products. Invertible basis changes move the coordinate block to any $P\otimes Q$ as stated, and the trace identity allows cyclic permutation.

## Sharp binary control

[block-seven.json](proofs/block-seven.json) is an ordinary 23-term decomposition over $\mathbb F_2$ with seven first factors in the top-left coordinate block. It came from the first binary catalogue record in [the local ordering](stats.py). Run the [independent check](hookcheck.py) below to check all 729 entries and the count directly from the 23 triples. This shows sharpness among ordinary length-23 lists. It does not realize a W.

~~~
python -B hookcheck.py
~~~

