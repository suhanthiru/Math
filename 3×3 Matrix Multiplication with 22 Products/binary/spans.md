# How far a W solution must move from a given paired span

Everything here is over $\mathbb F_2$. The only tensor rank theorem needed for the first two tests is $R(T)=23$. The two-exception test also uses the [five-occurrence exclusion](README.md). No assumption that a rational algorithm comes from one of the catalogue records is made.

For a length-23 decomposition $(A_i,B_i,C_i)$ in trace order put
$$
 Q_i=B_i\otimes C_i,\qquad S=\langle Q_i:i=1,\ldots,23\rangle,\qquad D=T(A^*).
$$
The $Q_i$ form a basis of $S$ by minimality and $D\subset S$ has dimension nine. Here $T(A^*)$ is the subspace of all first-mode contractions. A **simple point** of $S$ is any nonzero rank-one $9\times9$ matrix in $S$. A hypothetical solution consists of twenty ordinary products and
$$
 x\otimes q+a\otimes d,\qquad
 q=b\otimes c,\quad d=y\otimes c+b\otimes z\in\mathcal T_q,\qquad
 \mathcal T_q=B\otimes c+b\otimes C .
$$
Both $x,a$ are nonzero and independent. The matrices in this display are paired matrices, so their ranks are unrelated to the ordinary $3\times3$ ranks of $b,c,y,z$. Write $w_i$ for the paired matrix of ordinary product $i$.

**Result.** For every tested $S$, at least three of the twenty $w_i$ must be outside $S$. The tests use every one of the 64,159 records, in all three cyclic orientations. This gives 192,477 tests with possible repetitions of the underlying subspace. All twenty products may change, both in the first factor and in the paired factors. The result passes to any common symmetry preserving $T$ applied to the reference and its paired span. It constrains a candidate solution relative to the catalogue, with no assertion that this catalogue covers all solutions.

## Reproduction

Start with [schemes.bin](schemes.bin). The input uses 69 little-endian unsigned 16-bit integers per algorithm, in output order, hence the transpose on its third factor before rotation. Its SHA-256 is recorded in [spanproof.py](spanproof.py). The parent [catalogue script](../catalogue.py) explains its derivation. Each search verifies all 729 coefficients of the input before using the decomposition.

~~~
python -B spanproof.py pairspan span19 span18
python -B spanproof.py --replay pairspan span19 span18
python -B spancheck.py
~~~

The first command audits the recorded blocks. The second regenerates every search in a fresh temporary directory under this folder. The third independently reconstructs seven sample orientations. The full search uses Rust, the sample uses only Python. At each level, the earlier level is a prerequisite. Run the five-occurrence proof too when checking the last part.

## Computing with a fixed span

Enumerate the simple points by intersecting $S$ with $b\otimes C$ for every nonzero $b$. Project each $Q_i$ along $b$ in the left component and take the kernel on the 23 coordinates. Every nonzero member of this kernel gives exactly one simple point with left factor $b$. All 23 coordinate points occur. There were at most 30 simple points in each tested span.

The hyperplanes of $S$ containing $D$ have equations
$$
 \lambda\cdot m=0,\qquad \lambda\ne0,\qquad \sum_i\lambda_i A_i=0,
$$
where $m$ is the coordinate mask of a paired matrix. The relation space has dimension 14. A subspace $H$ of codimension two containing $D$ is the common zero set of three nonzero equations $\lambda,\mu,\lambda+\mu$, with the smallest two determining the subspace uniquely. For each $H$ put
$$
 F(H)=\langle h\in H:\operatorname{rank}h=1\rangle .
$$
If a search needs dimension at least $k$ for $F(H)$, every containing hyperplane must satisfy the same inequality. On a hyperplane the coordinate points outside the support of $\lambda$ already belong to $F$. It suffices to restrict the remaining even-parity points to that support and compute a small binary rank. The corresponding calculation for two equations uses the union of their supports.

The rank-two lists use 155 three-dimensional subspaces in a fixed five-dimensional space of left probes. Every rank-two matrix is killed by some such subspace since its left kernel has dimension seven. For each probe subspace impose 27 homogeneous binary equations on the 23-coordinate mask. Enumerate the resulting kernel and test actual matrix rank. The [independent check](spancheck.py) uses 35 two-dimensional subspaces in a four-dimensional space of right probes and also reconstructs simple points by all 511 right directions.

For a rank-two matrix $R=u\otimes v+u'\otimes v'$ there are six simple matrices $q$ for which $R+q$ has rank one. They come from choosing any basis of a two-space and the corresponding dual coefficients. The simple matrices $q$ with $R\in\mathcal T_q$ are exactly the three crossed pairs
$$
 u\otimes v',\quad u'\otimes v,\quad (u+u')\otimes(v+v').
$$
Indeed the two factors of $q$ must lie in the two supports of $R$. In the displayed bases $R$ is the identity. Projection along both factors of $q$ must kill this identity, which means that those two nonzero binary coordinate vectors are orthogonal. There are three choices.

## All twenty pairs in S

Since $\bar x\ne0$ modulo $a$, projecting the first mode by $a$ forces $q\in S$. It follows that $d\in S$. The twenty ordinary pairs, $q$ and $d$ are independent. Otherwise a subset of at most 21 of these matrices spans $D$, and at most one matrix in the subset costs two products. This contradicts $R(T)=23$. Their span is a hyperplane $H$ of $S$ containing $D$. The 21 simple pairs span $F(H)$, since a further independent simple pair would give rank at most 22.

Conversely suppose $F(H)$ has dimension 21 and $q$ is any simple point of $H$. It suffices to test
$$
 (\mathcal T_q\cap H)\setminus F(H)\ne\varnothing .
$$
One may include $q$ in a simple basis of $F(H)$ and extend it by the tangent matrix to a basis of $H$. Expanding $T$ on it recovers the required form, with all degeneracies ruled out by rank 23. [pairspan.rs](pairspan.rs) computes the kernel of the projection by both factors of $q$ on $S$, then evaluates the two equations cutting out $F(H)$. It includes a synthetic positive and negative tangent control.

The [first search](proofs/pairspan.json) checked 3,153,350,691 hyperplanes, of which 435,643 passed the dimension test. All 10,176,733 simple-point tests failed.

## One ordinary pair outside S

Suppose $w$ is the exception, with first factor $u$. Project by $S$ in the paired space and by $a$ in the first mode. The two remaining terms give
$$
 \bar x\otimes(q\bmod S)=\bar u\otimes(w\bmod S).
$$
Point capacity implies $\bar u\ne0$. Thus $u=x$ modulo $a$ and $q$ is outside $S$. Change $x$ by $a$ if necessary, absorbing the corresponding multiple of $q$ in $d$. Now $R=q+w$ and $d$ are rank-two matrices in $S$. The nineteen known ordinary pairs span a space $F$ of dimension 19, and $H=F+\langle R,d\rangle=F+D$ has dimension 21. Dependence would realize $T$ in at most $20+2$ products. A simple in $H$ outside $F$ would replace one of $R,d$ by a simple, again impossible. Hence $F=F(H)$.

For every such $H$, [span19.rs](span19.rs) labels rank-two matrices by their classes in $H/F$. It searches for a common $q$ outside $S$ that reduces the rank of one matrix and is crossed for a second matrix in a different nonzero class. This is necessary and sufficient. If successful, the two matrices and any simple basis of $F$ expand $T$ in the desired form.

The [second search](proofs/span19.json) reached 748,263 spaces with $\dim F(H)=19$, containing 4,120,566 rank-two matrices outside the simple spans, counted over spaces. It found no such common $q$.

## Two ordinary pairs outside S

Let $u,v$ be the first factors of the two exceptional pairs $w,w'$. The bars below again mean reduction by $a$. None of $\bar x,\bar u,\bar v$ is zero, and they cannot all coincide, since that would give five occurrences on the line through $a,x$. First reduce by $S$ and by $a$.

**If $q\in S$**, necessarily $\bar u=\bar v$ and $w+w'=R\in S$. Write $v=u+\epsilon a$. Let $F$ be the span of the eighteen known ordinary pairs and $q$. Then
$$
 T\in A\otimes F+u\otimes R+a\otimes d',\qquad d'=d+\epsilon w'\in S.
$$
Here $F$ has dimension 19 by independence of the simple pairs in the full expansion. Also $R\notin F$ by the point bound and $d'\notin F+\langle R\rangle$ by the full bound. Thus $H=F+D$ has dimension 21. A further simple in the $R$ class modulo $F$ would give point rank at most 20. A further simple in either of the other two nonzero classes would replace $d'$ and give full rank at most 22. Thus $F=F(H)$.

Test every simple $q\in H$ and every rank-two $R\in H\setminus F$. For $w'$ try the six simple rank reducers outside $S$ and also use a zero shift for $\epsilon=0$. If $\pi_q$ is projection along both factors of $q$, the test is the linear equation
$$
 \pi_q(d')=\pi_q(\epsilon w'),\qquad d'\in H,\quad d'\notin F+\langle R\rangle.
$$
The final exclusion is one affine equation on $H/F$ since $R$ gives a nonzero class in a binary two-space.

**If $q\notin S$**, the three first factors modulo $a$ must be distinct, with sum zero, and the three paired factors must have the same nonzero residue modulo $S$. Change $x$ by $a$ if needed so $x=u+v$. Then $R=q+w$, $R'=q+w'$ and $d$ lie in $S$. Put $F$ equal to the span of the eighteen known ordinary pairs. The three new matrices are independent modulo $F$, since any two cost at most four products. They generate $H/F$ with $H=F+D$ of dimension 21.

A further simple in $H$ with a $d$ component would let us use eighteen products, this simple and just $q,w,w'$, for at most 22. A further simple representing $R,R'$ or $R+R'$ would allow one more ordinary pair in $S$. Indeed solve for one of $w,w'$ in terms of this simple, the other summands of the class, and $F$. Absorb all first-factor coefficients into the corresponding terms, allowing the transverse coefficient of $q$ to change. The previous exclusions apply. Therefore $F=F(H)$. For each $q$ outside $S$ we need two independent classes containing rank-two matrices reduced by $q$ and a third independent class containing a rank-two matrix crossed at $q$.

[span18.rs](span18.rs) rechecks the same 748,263 spaces for the first case. It makes 84,943,104 tests without a shift and 426,141,236 tests with a shift. The second case has 11,729,279 spaces. Neither case succeeds. [The run record](proofs/span18.json) binds the counts to the block hashes.
