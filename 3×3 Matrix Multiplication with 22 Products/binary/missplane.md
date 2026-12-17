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
Split $X=X_0+X_1$ and $Z=Z_0+Z_1$ into rank-one matrices. There are three unordered splits for each over this field, by the six ordered bases in dimension two. For some $i,j,\epsilon$ in $\mathbb F_2$ the following affine space must contain a rank-one matrix:
$$
 L(h)+X_i+Z_j+\epsilon q+F .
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

