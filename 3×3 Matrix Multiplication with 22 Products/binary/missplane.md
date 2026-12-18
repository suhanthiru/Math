# Six factors in a plane missing the center

Work over $\mathbb F_2$ in trace order. A binary collision means the identity
$$
 T=x\otimes b\otimes c+a\otimes y\otimes c+a\otimes b\otimes z+
 \sum_{i=1}^{20} A_i\otimes B_i\otimes C_i.
$$
We count all 23 terms, with multiplicity. The binary rank theorem makes every term nonzero, every list of paired factors independent, and each of $(a,x),(b,y),(c,z)$ independent. Any dependence among paired factors eliminates at least one term by absorbing its third coefficient into the others. We use [the quotient table and the line bounds](README.md).

## A six-point reduction

Suppose a three-dimensional space $Y$ contains at least six first factors. By [the through-center result](planes.md), $a\notin Y$. At most five [ordinary terms](projected.md) lie in $Y$, so exactly five are present along with $x$. There are seventeen exterior terms, including the two at $a$. The [row exclusion](rows.md) and the quotient bounds leave exactly seven possible types for $Y$, all with rank seventeen after projection. In particular the exterior list is optimal after projecting by $Y$.

The four-space $U=Y+\langle a\rangle$ has exactly eight terms by the [four-space theorem](blockcross.md). Thus in the quotient by $Y$ exactly two terms have first factor $p=a\bmod Y$. Also the six positions in $Y$ are **distinct**. Otherwise the repeated image in $U/\langle a\rangle$ lies on three lines. Each line contains at most three positions in this quotient by the through-center result. They have the repeated point in common, so the total is at most $3\cdot3-2\cdot2=5$. The same argument works whenever there are eight terms in a four-space through $a$.

Let $m$ be the missing nonzero point of $Y$. There are precisely two forms $r,t\in Y^*$ taking value one on both $x,m$. They are independent. Each is active on exactly two ordinary terms in $Y$ besides $x$. These pairs are disjoint, since $x,m$ are the only points where both forms are one. The points in each pair sum to $x+m$, the location of the fifth ordinary term. The sum of the second and third pairs for each of these two pairs has matrix rank two. Indeed, if the two ordinary products shared either the second or the third factor, a change of basis on the other two factors would replace one first factor by the sum. It preserves the W triple and makes $x+m$ repeated in $Y$, which was just excluded. Any $h\in Y^*$ outside $\langle r,t\rangle$ is one on $x+m$, so selects one term from each pair as well as the fifth term.

Choose linear representative extensions of forms on $Y$. Write $L(u)$ for the contraction of $T$ by the representative for $u$. Put $q=b\otimes c$ and $D=y\otimes c+b\otimes z$. If $F$ is the span of the seventeen exterior second and third pairs, the necessary tests are
$$
 X\in L(r)+q+F,\quad Z\in L(t)+q+F,\quad
 \operatorname{rank}X=\operatorname{rank}Z=2.
$$
Split $X=X_0+X_1$ and $Z=Z_0+Z_1$ into rank-one matrices. There are three unordered splits for each over this field, by the six ordered bases in dimension two. For some $i,j,\epsilon$ in $\mathbb F_2$ we need
$$
 L(h)+X_i+Z_j+\epsilon q+F \text{ must meet the rank-one locus.}
$$
Allowing both bits for $\epsilon$ is safe. In the actual solution it is $h(x)$. In the actual exterior basis the two terms making $D$ have identical first factors even before projection. Their coefficients in each shift are therefore equal. One may impose this equality when retaining the actual basis. Relaxing this requirement only enlarges the search.

## Five types by groups at fixed first factors

For types 414, 416, 427, 428 and 432, [grpmin.rs](grpmin.rs) uses the projected lists from [the plane computations](planes.md). It merges lists having the same paired sum at each first factor, up to the 168 symmetries of the inner index. [missproof.py](missproof.py) can check coverage directly in Python by applying all 168 transformations to each retained representative and deleting the resulting records from the set of all grouped inputs. At $p$ we require exactly two products. If $D=b_0\otimes c_0+b_1\otimes c_1$, [the crossing criterion](projected.md) gives precisely three possibilities for $q$:
$$
 b_0\otimes c_1,\qquad b_1\otimes c_0,\qquad (b_0+b_1)\otimes(c_0+c_1).
$$
For each form the two exterior terms there contribute either $0$ or $D$. All other groups use the [successive idempotent refinements](planes.md) to allow all changes of basis, retaining each choice of basis consistently across the three tests. [missplane.rs](missplane.rs) solves the first two rank-two tests and the last rank-one test using [grp_core.rs](grp_core.rs). Any hit stops the run and prints the group, chosen terms and masks.

| Type | Grouped representatives | Distinguished groups | First tests | First successes | Compatible second successes | Final tests | Final successes |
|---|---:|---:|---:|---:|---:|---:|---:|
|414|43|149|6,258|1,444|0|0|0|
|416|282|831|34,902|7,749|18|2,592|0|
|427|55|218|9,156|1,589|0|0|0|
|428|197|434|18,228|2,212|0|0|0|
|432|924|3,225|135,450|9,243|125|18,000|0|

The [record](proofs/miss.json) binds the five input lists to their classification records. Each distinguished group gives $3\cdot7\cdot2=42$ initial calls. Each compatible pair gives $6^2\cdot4=144$ final calls. Run with assertions enabled and Rust edition 2021. The first two commands regenerate the five input classifications from the rank table.

~~~
python -B planesproof.py --replay 414 416 427 432
python -B groupcheck.py --replay
python -B missproof.py --replay --cross
~~~

## A four-space containing a row

The following additional exclusion uses [the row computations](rows.md). It also applies without a particular choice of $Y$.

**Lemma.** If a four-space $U$ contains a complete row or column space $V$ and contains both $a$ and $x$, then at most seven of the 23 first factors lie in $U$.

Assume eight and take $V$ to be the top row. If $a\notin V$, the six remaining positions in $U/\langle a\rangle$ lie in the image of $V$. This contradicts the bound of five in the [point quotient](rows.md). Thus $a\in V$. Write $U=V+\langle w\rangle$, where $w$ has zero top row. The lower rows of $w$ have rank one or two. The corresponding classes 248 and 249 both have quotient rank fourteen.

Of the fifteen exterior pairs $(A_i\bmod U)\otimes B_i$, fourteen are independent. Indeed at least fourteen are needed by rank. If independent as a list of fifteen, all exterior $C_i$ have column zero equal to zero by contraction of the quotient. The full tensor on this column requires nine independent $B$ directions, more than the eight interior terms. The exterior pairs thus have a unique relation $\delta$ and the exterior $C_i$ have column zero equal to $\delta_i d$ for a fixed $d\ne0$.

Project that column of $C$ modulo $\langle d\rangle$, killing all exterior terms. The target has $B$-support
$$
 H_d=\{B:Bd=0\}
$$
of dimension six, as is seen by contracting against the top row entries and the two independent column functionals annihilating $d$. There are at most seven distinct interior $B$ vectors because the factor $b$ occurs twice. If the seven are independent, contracting by the $w$ coordinate shows that every interior term outside $V$ has zero projected column. Indeed, the target vanishes in that coordinate and the repeated $b$ occurs at most once outside $V$ since $a\in V$. The row bound of five contradicts the required rank six. Consequently the interior $B$ span equals $H_d$.

Apply $B\mapsto Bd$ to the **full** tensor. Only exterior products can now contribute. Comparing the top row with column zero implies
$$
 \left\langle B_i d:\delta_i=1\right\rangle=\mathbb F_2^3.
$$
Choosing a basis of fourteen exterior pairs gives an optimum of the quotient. The remaining pair is a simple sum of the basis. The support of this sum must have at least three independent $B_i$, since the additional $B$ lies in their span. Class 249 is excluded by [the 117-list calculation](rowpoint.py) in [rowcert.py](rowcert.py).

For class 248 take $w=e_{10}$. Choose fourteen exterior terms as above. Write their unique coefficients in the quotient as $C_i^0$, and set the extra coefficient to zero. Then all fifteen actual coefficients have the form
$$
 C_i=C_i^0+\delta_i[d\mid Z],\qquad Z\in\mathbb F_2^{3\times2}.
$$
Here $C_i^0$ has column zero equal to zero. Set $v_i=B_i d$. The space
$$
 E=\left\langle v_i\otimes(\delta_i,C_i^{0\prime}):1\le i\le15\right\rangle
$$
uses the last two columns $C_i^{0\prime}$. We may identify the first column with one scalar in the direction $d$ after applying $B\mapsto Bd$. Subtracting that scalar times $Z$ from the remaining columns gives the displayed coordinates. By comparing the coefficients at the three top row entries and at $e_{10}$, respectively, we must have
$$
 e_j\otimes(1,Z)\in E\ (0\le j\le2),\qquad
 e_0\otimes(0,[d\mid0])\in E .
$$
These imply the linear conditions for the point $e_{10}+e_{01}$ in [sixaudit.rs](sixaudit.rs), by adding the last containment to the one at $j=1$. The [class-248 replay](sixcert.py) checked these conditions for every extra sum supported on at least three basis positions in every projected optimum. The result there is zero. This proves the lemma. The full set of conditions above is invariant under the stabilizer of $U$, so the normalization of the optimum does not restrict $w$-lifts or the center.

A separate direct calculation uses [corner15.rs](corner15.rs) and [cornerrest.rs](cornerrest.rs). Among 686,853 normalized bases, the first program tests 4,070,007 additional simple points. Of these 430,783 have sufficient support dimension. There are 86,751 admissible directions and 41,879 cases that admit some $Z$ for the three top coordinates. Testing all 64 choices each gives 85,058 successes at the top three coordinates and **none** at the fourth. The subsequent checks in the second program are never reached.

~~~
python -B rowcert.py --point-only
python -B sixcert.py --replay
rustc -Awarnings --edition 2021 -O corner15.rs
rustc -Awarnings --edition 2021 -O cornerrest.rs
./corner15 projected248.txt corner15.bin
./cornerrest corner15.bin cornerrest.list 8
~~~

In particular, for types 411 and 413, use the notation of [the leaf classification](leaves.md). The case where $p=a\bmod Y$ is the surviving top coordinate is excluded by the lemma. A center whose image is **any other nonzero vector** must be handled separately.

## Two types using the column-zero restriction

The following independent calculation covers **all** projected positions $p$ for 411 and 413. It includes the surviving top coordinate. Thus the four-space lemma just proved is not a dependency for this computation.

Write $Y=L+\langle e_{10}\rangle$ where $L$ is the two-space in the top row annihilated by $t\ne0$. Use the [104,017 paired spaces and their component decomposition](leaves.md). A shear from row one to row zero, if present when normalizing the five-coordinate tensor, can be removed. It acts trivially on the quotient by the whole row and $e_{10}$, and its action on the third coefficients with zero column zero is trivial. Thus it is possible to retain $e_{10}$ itself when carrying the plane to the stated form. All seven $t$ are included.

### Which crossing must be tested

For a fixed paired space, group a chosen simple basis by its second factors. Within a group at a fixed second factor, put the first vectors into reduced echelon form and apply the inverse change to the third vectors. This preserves $F$. No such group has more than two terms because a point has multiplicity at most two even in the full tensor. All products sharing a first or second factor lie in the same component, since their sum is a simple point.

The exterior $b$ must occur exactly once, at $p$. Indeed the term at $x$ in the plane already has second factor $b$. In particular this group is unchanged in reduction. At a possible $y\ne b$, let $a_j,c_j$ denote the normalized first and third vectors. In order to recover a term at $p$ with third factor $c$, one must have
$$
 p=\sum_j u_j a_j,\qquad c=\sum_j v_j c_j,\qquad \sum_j u_j v_j=1 .
$$
This follows from the inverse basis change. [mlcut.rs](mlcut.rs) generates every such choice in the same component as $b$. The third factor at $b$ must differ from $c$. Also $c$ cannot already occur at two unchanged singleton second factors, since its interior occurrence would make three. We may relax the equal-lift requirement at $p$ and hence use the entire normalized $F$ for each of the three tests. A negative in this larger set suffices.

### A necessary support dimension

Write $c_{i0}=C_i e_0$ for column zero of each exterior term. Let
$$
 H=\operatorname{span}\{B_i:c_{i0}\ne0\},\qquad
 H_q=H+\begin{cases}
 \langle b\rangle & c e_0\ne0,\\
 0 & c e_0=0 .
 \end{cases}
$$
The subspace $H$ is unchanged by a change of basis at equal second factors. In column zero the target has $B$-flattening rank nine and uses only the top row in the first mode. Quotient the second mode by $H_q$. Both the exterior and the transverse term disappear, so the five ordinary terms in $Y$ must supply flattening rank $9-\dim H_q$. Equality to five would require their projected second factors to be independent and all five corresponding columns to be nonzero. Contracting on the first coordinate $e_{10}$ would force a zero column at every one of those five positions outside $L$. There is such a position because the five are distinct. Consequently
$$
 \dim H_q\ge5.
$$

All exterior contributions on column zero are confined to the component containing the surviving top-row direction. Indeed the three corresponding contractions belong to the paired subspace at this direction. The components have disjoint coordinates and every basis change considered is internal to a component. The implementation checks the coordinate support in every input. A crossing from any other component has $c e_0=0$, so the one-component filter accommodates all these possibilities together.

At least one of $r,t$ is nonzero on $L$. On column zero the contraction of the target depends only on this restriction. For a rank-two success there must be a nonzero vector $v$ on which the three-column matrix vanishes. For each of the three nonzero restrictions $j$ and each of the seven vectors $v$ the code tests
$$
 L(j)_0 v+b\,((c e_0)^{\mathsf T}v)
 \ \in\ \langle B_i:c_{i0}^{\mathsf T}v=1\rangle .
$$
Here $L(j)_0$ is the representative contraction restricted to column zero, written as a matrix with nine rows and three columns. This necessary test permits every exterior shift. The only column-zero data needed are those of the one component.

### Complete restoration tests

Combine the surviving component choices and use the [batch membership masks](leafscan.rs) on batches of up to 64 bases whose sum has dimension at most 24. For each $q$ test all seven forms for rank two in $L(r)+q+F$. Each result carries its membership mask intersected with the bases allowing that $q$. For every pair of distinct forms with intersecting masks, take all $6^2$ choices of one summand from each and both values of $\epsilon$. The rank-one test requires a three-dimensional kernel in a fixed four-dimensional probe. Its fifteen possible hyperplanes give complete coverage. Membership must hold for a common basis through all three tests.

| Type | Paired spaces | Component choices before filters | After filters | Complete bases tested | Pairs of first successes | Final tests | Hits |
|---|---:|---:|---:|---:|---:|---:|---:|
| [411](proofs/miss411.json) | 48,761 | 14,924,919 | 183,419 | 1,118,912 | 14,917 | 1,074,024 | 0 |
| [413](proofs/miss413.json) | 55,256 | 6,482,123 | 147,766 | 1,188,613 | 25,515 | 1,837,080 | 0 |

The [replay](mlcheck.py) uses three controls in [mltest.rs](mltest.rs). One checks basis changes at the second crossed group. A second compares both rank searches against direct enumeration of every sum in sample spaces using independent Gaussian rank. The third plants a solution in synthetic affine targets to check that the final test can accept. It is not a solution for matrix multiplication.

~~~
python -B leafproof.py --replay --prepare-only --from-table
python -B mlcheck.py --test
python -B mlcheck.py --replay
~~~

## Conclusion

Together with [the through-center argument](planes.md), the seven exclusions give **at most five occurrences in every three-dimensional subspace** in every mode of any binary collision. In particular if four factors lie on any line, the other nineteen have pairwise distinct nonzero images modulo that line. A four-space containing such a line has at most seven occurrences, by considering the three planes between that line and the four-space. These conclusions require neither a prescribed matrix rank for a center nor an assumption about how a scheme is obtained.

