# Bounds in dimensions four and five

Work over $\mathbb F_2$ with [the trace convention and quotient ranks](README.md). All counts in this note include multiplicity. We use the [row and column bounds](rows.md), including their version after projecting by a center. The result concerns **all** binary W solutions. It does not require any assumptions on their proximity to known algorithms or on the ranks of the three center matrices.

**Theorem.** In the length-23 expansion of a W solution, in each mode, every four-dimensional subspace contains at most eight factors and every five-dimensional subspace contains at most eleven.

## The corner block

By the quotient table the only five-space needing work is of type 87. In suitable coordinates it is
$$
 S=\{A:A_{ij}=0\text{ for }i,j>0\}.
$$
Write $h=e_{00}$, $R=\langle e_{01},e_{02}\rangle$, $L=\langle e_{10},e_{20}\rangle$, so $S=R\oplus\langle h\rangle\oplus L$. Denote by $B_0,C_0$ the first row of $B$ and the first column of $C$, respectively, and by $B_1,C_1$ the complementary parts. The tensor modulo $S$ uses only $B_1,C_1$ and has rank eleven. Every product in an optimum uses only those two parts. In fact, contracting by a functional on a missing part gives a zero relation on a paired list which is independent by minimality.

The optimal decompositions of this corner block contain no W triple. [suball.rs](suball.rs) uses the unconditional table and the six elementary promotions in [general.rs](general.rs), none of which requires the theorem here. It generates 2,670 labeled first profiles, 54 up to symmetry, by the multiplicity recursion described in [planes.md](planes.md). All completions are enumerated with inner symmetry reduction, giving 4,482 leaves on twelve profiles and 801 lists after permutations at equal first factors. The [replay](blockcross.py) checks every list against all 729 coefficients of the projected tensor and runs the [direct triple test](../catalogue.py). [projectw.rs](projectw.rs) also tests the grouped criterion, giving 7,533 crossed trials and no W.

## Excluding twelve factors in the five-space

Suppose twelve factors are in $S$. The eleven exterior products yield an optimum. Let $a$ be the first center of W. Every vector in $S$ is written $r+\lambda h+s$ with $r\in R$ and $s\in L$.

### The center in the five-space

Project by $a$. Ten positions are in the image of $S$ and eleven outside. If $a\ne h$, one of the row or column spaces $R+\langle h\rangle,L+\langle h\rangle$ does not contain $a$. In the [two-projection inequality](rows.md) take this row or column, $d=3$, $r_{\rm total}=21$, $n=10$, $b=11$. It gives $k=3$ and at least six positions in the image of that row or column. The bound there is at most five.

If $a=h$, work in $T_h$. For the ten inside products put $u_i=r_i+s_i$, $v_i=(B_i)_0$, $w_i=(C_i)_0$. The $v_i$ span dimension three, since projecting to $B_0,C_1$ gives the two surviving entries in column zero, each contributing an identity pairing of size three. The $B_0,C_0$ block now vanishes, so
$$
 \sum_i u_i\otimes v_i\otimes w_i=0.
$$
Consequently $P=\langle u_i\otimes w_i\rangle$ has dimension at most seven. The $B_1,C_0$ block shows that it contains $R\otimes C_0$, of dimension six. Thus the span of the $s_i\otimes w_i$ has dimension at most one. For $s_i\ne0$ the $w_i$ then span at most one dimension. The corresponding $r_i\otimes w_i$ supply at most two dimensions. At most three positions have $s_i=0$, by the image row bound at $h$. Together they cannot span all six.

### The center outside the five-space

If the transverse first factor $x$ is outside too, the projected optimum would contain W. A degenerate projected triple is also impossible since it would shorten the optimum. Hence $x\in S$. The two exterior terms at $a$ have second and third factors supported in $B_1,C_1$, so the transverse term $x\otimes b\otimes c$ has those supports as well. All three blocks involving $B_0$ or $C_0$ must therefore be supplied by the remaining eleven terms inside $S$.

On those eleven terms put $u_i=r_i+\lambda_i h+s_i$, $v_i=(B_i)_0$, $w_i=(C_i)_0$. The three required blocks imply
$$
 \begin{aligned}
 P=\langle u_i\otimes w_i\rangle&\supseteq(R+\langle h\rangle)\otimes C_0,\\
 Q=\langle u_i\otimes v_i\rangle&\supseteq(L+\langle h\rangle)\otimes B_0,\\
 \sum_i u_i\otimes v_i\otimes w_i&=h\otimes I_3 .
 \end{aligned}
$$
For example, contract the $B_1,C_0$ and $B_0,C_0$ equations against all nine $B$ coordinates to get the first inclusion. In particular
$$
 \dim\langle s_i\otimes w_i\rangle\le2,\qquad
 \dim\langle r_i\otimes v_i\rangle\le2.
$$
Let $W_0=\langle w_i:s_i\ne0\rangle$, $V_0=\langle v_i:r_i\ne0\rangle$. These spaces have dimension at most two by taking the right supports of a basis of each of the two preceding spans. If $\dim W_0\le1$, project $P$ by $W_0$ in its second factor. At least $3(3-\dim W_0)\ge6$ terms with $s_i=0$ are required. They would all lie in one row. The analogous argument applies to $V_0$. Hence both dimensions are two.

Both $P,Q$ now have dimension eleven. Each is spanned by a basis of eleven nonzero pairs. In particular $v_i,w_i\ne0$ for every index. Each of the two spans bounded above by two has independent left supports and independent right supports in a simple basis. For example the $r_i$ span $R$ by the inclusion for $P$, and all $v_i$ are nonzero. Thus, for $r_i\ne0$, the pairs $r_i\otimes v_i$ are exactly two possible values $r^{(j)}\otimes v^{(j)}$, $j=1,2$, with independent first and independent second entries. Indeed the sum of these two pairs has rank two. The same holds for $s_i\otimes w_i$.

For either value $j$, the $w_i$ in its group span the whole three-space by the inclusion for $P$ and independence of $r^{(1)},r^{(2)}$. Their sum is zero, by the $R$-component of the third equation above. Hence the group has at least four members. Interchanging rows and columns gives at least eight indices with $s_i\ne0$. There are at most three left with $s_i=0$.

On the other hand, in **each** of the two $r$-groups, at least one $w_i$ lies outside $W_0$ by spanning. At least two do, since their sum in the one-dimensional quotient by $W_0$ is zero. These four indices must have $s_i=0$, a contradiction. This finishes the five-space bound.

## The four-spaces

Only types 248, 249 and 268 have quotient rank bound below fifteen. The first two contain a whole row or column. In the [two-projection inequality](rows.md) take $r_{\rm total}=23$, $d=3$, $b=14$ and $M=6$. This gives at most $\lfloor(4\cdot6+2)/3\rfloor=8$ terms.

After a column permutation type 268 is $Y=R+L$ in the notation above. The quotient is the direct sum of type 87 and $h\otimes I_3$, with different supports in each mode. Its rank is fourteen by the table and concatenation. Here is the additional fact needed about its optima.

**Splitting lemma.** Let $X\in A_1\otimes B_1\otimes C_1$ have rank $d$ over any field. Add $h\otimes I_m$ on new, disjoint spaces $\langle h\rangle,B_0,C_0$. In every length-$(d+m)$ decomposition exactly $m$ terms have first factor along $h$ and the others use only $A_1,B_1,C_1$.

To prove this, take the span of the first and second pairs. It contains $h\otimes B_0$ by contracting against $C_0$. Projection by $h$ has image of dimension at least $d$, since a basis chosen from its simple generators expresses $X$. Thus equality holds in both dimensions and the paired list is independent. Take $d$ terms projecting to a basis $a_i\otimes b_i$ of that image. Their third coefficients $c_i$ in the expression of $X$ form an optimum with them. In particular $b_i\in B_1,c_i\in C_1$. Write the chosen original first factors as $a_i+\mu_i h$. Since the only kernel is $h\otimes B_0$, the $C_1$ contractions imply $\sum \mu_i b_i\otimes c_i=0$. Independence gives $\mu_i=0$. The span is therefore the direct sum of the two paired spans. A simple vector cannot have nonzero components in both diagonal blocks. This proves the assertion, including the third coefficients by uniqueness in the paired basis.

Nine occurrences in $Y$ would leave a fourteen-term optimum. Its three terms at $h$ lift to $S$, which would then have at least twelve occurrences. This contradicts the five-space bound.

## Replay

With the input rank table and the [row proofs](rows.md) available, run the following in this folder. The script checks the exceptional class sets, the coordinate identifications, the profile enumeration and the optimal-list test against [its record](proofs/blockcross.json).

~~~
python -B blockcross.py
~~~

