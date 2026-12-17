# Six occurrences in a plane through the center

All statements concern $\mathbb F_2$. Use [the binary hypotheses](README.md) and let a plane mean a three-dimensional vector subspace $Y$ of one matrix factor. Write $a$ for the center in that factor. Count occurrences among the 23 products, including the two copies of $a$.

**Result.** Every plane $Y$ through $a$ contains at most five occurrences. This page treats types 414, 416, 427, 428 and 432. The [two remaining cases](leaves.md) cover types 411 and 413. There are no hypotheses on the other two modes. The search uses the rank and line bounds in the main note and enumerates the entire quotient. It makes no use of the catalogue of full algorithms.

All planes other than the row and column spaces of type 410 have quotient lower bound at least 17. For type 410 the [row calculation](rows.md) already excludes six. Thus a plane with six occurrences must have quotient rank exactly 17, with seventeen exterior products giving an optimal decomposition.

## How to replay

~~~
python -B planesproof.py 414 416 427 432
python -B planesproof.py --replay 414 416 427 432
python -B groupcheck.py --cross
python -B groupcheck.py --replay
~~~

The first and third invocations audit the stored data. Each replay command recompiles in a temporary project subdirectory and regenerates it from the quotient table. Each step requires its dependencies in the main note. File and block digests are checks on reproducibility. The proof of exclusion uses enumeration, including the second pass on every deferred first-factor profile.

| Type | Basis of $Y$ | Labeled profiles | Representatives | Successful on first pass | Deferred | Projected lists |
|---|---|---:|---:|---:|---:|---:|
| [414](proofs/flat414.json) | 1, 2, 80 | 168,544 | 1,939 | 17 | 9 | 22,428 |
| [416](proofs/flat416.json) | 1, 2, 96 | 41,023 | 5,660 | 74 | 36 | 87,182 |
| [427](proofs/flat427.json) | 1, 16, 36 | 304,119 | 13,291 | 25 | 2 | 18,081 |
| [432](proofs/flat432.json) | 1, 16, 256 | 138,140 | 11,674 | 138 | 0 | 190,308 |

[flat17.rs](flat17.rs) uses quotient and row capacities at cost 17, including the general two-projection inequality with no special point assumptions. The profile generator [Small](general.rs) branches over multiplicities between zero and the remaining capacity. It rejects a prefix if even the sum of the remaining individual upper bounds cannot supply the required length. A complete profile is retained if lexicographically maximal over its stabilizer orbit for $Y$. The labels are counted after the chosen capacity and row filters.

[flatorder.rs](flatorder.rs) enumerates all pair completions for every first-pass success and cutoff. It uses the slice rank constraints of the main note. Equal first factors are interchangeable. At each assignment we may take the least pair among all remaining copies of that factor and their transforms under the symmetries fixing the assigned pairs. This retains a completion whenever one exists. Prior least choices survive later transformations because the group only shrinks. The list counts are after sorting and removing exact duplicates per profile. No second-pass cutoff remains. [planelift.rs](planelift.rs) verifies all lists against a basis of the quotient dual before calling [plane_core.rs](plane_core.rs).

## Two possible patterns

Work first modulo $a$. Four products in $Y$ remain. Their first factors are nonzero in $Y/\langle a\rangle$ and have multiplicities at most two by the four-per-line bound. The only patterns are $(2,1,1)$ and $(2,2,0)$. Each doubled direction determines a line with four products and must therefore have at least two points of matrix rank one. For types 414, 416 and 428 there is only one such line, spanned by the first two listed basis vectors. For 428 the basis is $1,16,96$.

Let $F$ denote the span of the seventeen exterior paired matrices $Q_i=B_i\otimes C_i$, viewed as $9\times9$ matrices. It has dimension seventeen by minimality. A functional $r$ on $Y$ can be extended to the first factor. Write $T(r)$ for the contraction by any such extension, taken modulo $F$. This class does not depend on the extension, as the quotient decomposition supplies all contractions vanishing on $Y$. The map $Y^*\to (B\otimes C)/F$ is injective. Otherwise the rank after quotienting by the line $\ker r$ would be at most seventeen, contradicting its lower bound of at least eighteen.

In the mixed case $(2,1,1)$ let $r$ annihilate the line through $a$ with four occurrences. A matrix
$$
 R\in T(r)+F
$$
is the sum of two singleton paired matrices. It has rank exactly two. Their sum cannot vanish by independence of the paired matrices. If it has rank one, the two products share their second factor or their third factor. For example if they share a second factor $v$, write the original first factors as $u,w$ and the last factors as $b,c$. Then
$$
 u\otimes v\otimes b + w\otimes v\otimes c =
 u\otimes v\otimes (b+c)+(u+w)\otimes v\otimes c .
$$
The new first factor $u+w$ lies on the four-occurrence line. This gives five on that line in a length-23 decomposition, excluded even without $W$. The argument when the third factors agree interchanges the other two modes.

Split $R$ in each of six ordered ways as $i+j$. For a second functional $t$ independent of $r$ and vanishing at $a$, take one representative modulo $r$. As $a$ varies there are three such choices. This functional selects both copies of the doubled direction and exactly one singleton, say $i$. The other choice is covered by exchanging $i,j$. Therefore
$$
 P\in T(t)+i+F
$$
must split as $l+d$, the two paired products at the doubled direction. This matrix has rank two since otherwise the point quotient has rank at most twenty. There are three unordered splittings. For the balanced case $(2,2,0)$ take two distinct allowed annihilators $r,t$ and choose $R\in T(r)+F$, $P\in T(t)+F$. Each sums the products in one doubled direction, so both have rank two. The center $a$ is the nonzero point in $\ker r\cap\ker t$ in either case.

## The last functional

Choose $h$ taking value one at $a$, and a possible transverse pair $q=b\otimes c$. The last equation is precisely
$$
 T(h)\in F+\langle R,T(t),i,l\rangle+\mathcal T_q,
 \qquad \mathcal T_q=b\otimes C+B\otimes c .
$$
Indeed the span on the right before the tangent term is the span of all twenty-one surviving paired matrices. The choices of first-factor coefficients along $a$ are independent. The first two equations give the other two coordinates of the lift. The argument works also in the balanced case. In the mixed case the second equation says $T(t)=i+l+d$ modulo $F$, which is why it is sufficient to add $i,l$ in the display. Any satisfying choice yields the required tensor, with degeneracies excluded by full rank 23.

* When the direction line is in $Y$, $q$ must be one of $i,j,l,d$. It already belongs to its tangent space. If $q$ comes from the singleton pair, just one of the opposite pair suffices as an additional generator. If it comes from the repeated pair, the mixed equation first supplies the other member once the singleton is added. Thus [plane_core.rs](plane_core.rs) tests all compatible choices by trying the distinguished member on one side and one generator on the other side.
* When the direction line is outside $Y$, $q$ must be one of the seventeen paired matrices of the projected list. [extplane.rs](extplane.rs) checks each in turn. In this case **both** $i$ and $l$ must be retained. A basis change in a repeated exterior group is covered by the enumeration of all unordered lists.

To find rank-two matrices in any of the affine fibers, fix a four-dimensional subspace of the last dual factor. The kernel of a rank-two matrix meets it in dimension at least two. For each of its 35 planes, require that the matrix vanish there. This imposes eighteen ordinary binary linear equations on the seventeen coefficients of $F$. Enumerate all solutions of those equations and test actual rank, deduplicating identical matrices. On the first eight projected lists the code also scans every one of the $2^{17}$ possibilities, independently of this shortcut.

| Type | Fibers compared with direct scan | Balanced choices | Mixed choices of $R,i,P,t$ | Inside tests | Exterior tests |
|---|---:|---:|---:|---:|---:|
| 414 | 1,160 | 0 | 1,902 | 45,648 | 97,002 |
| 416 | 1,628 | 0 | 48,524 | 1,164,576 | 2,474,724 |
| 427 | 405 | 0 | 34,026 | 816,624 | 1,735,326 |
| 432 | 454 | 29,163 | 138,294 | 5,418,792 | 11,514,933 |

All tests were negative. For the exterior test the three unordered splittings and seventeen possible exterior choices of $q$ give $51$ tests for each mixed candidate. In the table, inside or exterior refers to the position of the first factor of the transverse term.

## Combining equal quotient first factors

For larger enumerations first consider a group of $m$ equal projected first factors. Their paired sum has rank $m$ since any saving would violate the projected rank bound. Write the sum as $BC^{\mathsf T}$ with both matrices of column rank $m$. The factorizations of minimum length are precisely $(BG,C G^{-\mathsf T})$ with $G$ invertible.

[groupflat.rs](groupflat.rs) takes least representatives in the residual part of each group. The least possible next left vector is the least nonzero member of the column space. Conditional on it, the choices for its partner form a coset of the span of the remaining right vectors. In particular if the chosen product is $(u,v)$ and two later ones are $(e,g),(b,c)$, then $u$ is less than every other nonzero sum of the three left vectors, and $v$ is less than $v+g,v+c,v+g+c$. The two-position rule uses only the available comparisons. The root uses the ordinary inner group normalization. The later tests on assigned subsets are necessary since a minimum over all remaining factorizations and the current stabilizer can be chosen at each step. Earlier minima survive changes of the residual factorization and passage to a smaller stabilizer.

The representative lists change when using this reduction. The appropriate check is that the orbits of the grouped sums agree. [grpaudit.rs](grpaudit.rs) explicitly applies all 168 inner transformations, normalizes the two outputs and compares sets. The results for 414 and 416 are respectively 43 and 282 normalized grouped lists on each side.

A subset of the $m$ products, for some minimal factorization, has sum
$$
 B E C^{\mathsf T},\qquad E^2=E.
$$
Indeed selecting columns inserts a diagonal matrix of zeros and ones in a changed basis, and every idempotent is conjugate to such a diagonal matrix by its image and kernel decomposition. There are 2, 8 and 58 idempotents for $m=1,2,3$. For the first functional use all such masks. After a choice, split each group into the two complementary matrices. All minimal factorizations of the parts can be chosen independently because their ranks add to $m$. Repeat for the second functional. For the third functional project the linear system along the two factors of $q$, then test idempotence in the resulting affine solution set.

[grp_core.rs](grp_core.rs) uses $d=4,5,6,7$ according to the total number $\sum m^2$ of mask bits. It imposes vanishing on each $(d-2)$-space in a fixed $d$-dimensional probe, the same kernel principle as above. The corresponding numbers of subspaces are $35,155,651,2667$. It solves for masks before testing idempotence, so the linear relaxation never removes an admissible mask.


### Full calculation for type 428

The [replay](groupcheck.py) uses [grpfull.rs](grpfull.rs) for both locations of the transverse product. In the exterior case choose its paired matrix from any refined group. In a rank-$m$ matrix $BC^{\mathsf T}$ with $B,C$ of column rank $m$ these choices are precisely $(Bu)\otimes(Cv)$ for binary vectors $u,v$ of length $m$ with $u^{\mathsf T}v=1$. The identity minus the corresponding rank-one matrix has rank $m-1$. If a trial passes the linear and idempotence tests, split off that exact product before the final test. In the completed calculation no trial even passed the projected linear equations.

The profile count was 906 labeled, 139 canonical. Of these 77 were successful on the first pass and 33 needed further testing. All second passes finished. The 33,096 grouped results form 197 orbits under the inner group. [grpmin.rs](grpmin.rs) selects representatives. Independently, [groupcheck.py](groupcheck.py) constructs the 168-element orbit of each representative, checks disjointness and verifies equality to the full set of grouped results. The same Python program checks coverage of the separate full and grouped lists for 414 and 416.

In the [428 run](proofs/flat428.json) there were 21,272 choices for the first functional and 27,168 mixed choices after the second. The test for the last functional failed 326,016 times with an interior transverse term and 1,721,592 times with an exterior one, accounting for all choices.

### Consequence for the quotient by the center

The [remaining two types](leaves.md) also have no lift, after checking 298,050,921 choices of reduced bases. This gives the five-occurrence bound through any center. Thus, of the 21 projected first factors modulo $a$, at most one value can occur twice. Indeed, two distinct doubled values would span a plane together with $a$, containing six occurrences. A line $L$ through $a$ containing four occurrences has **nineteen distinct exterior first factors modulo $L$**. Any equality would again give six occurrences in a plane through $a$. These conclusions apply in every mode. A plane missing the center but containing the transverse factor is a different case.

