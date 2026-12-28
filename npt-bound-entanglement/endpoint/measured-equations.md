# A bounded inverse for the five-replica equations

> **Proof draft pending outside review.** The [same-project replay](four-replay-report.md) has passed and supersedes the progress notices below. The arbitrary-copy problem remains open.

28 December 2026. Computer-assisted result using the direct comparison with the factored rows. A fresh independent reconstruction is in progress. This note concerns the unrestricted qutrit Werner test for four copies.

## 1. Spaces and statement

Use the moment space, spin supports, charts and local path coordinates of [spin-supports.md](spin-supports.md). Use $D_a,D_b,G,W$ and the Hilbert–Schmidt conventions of [five-replica-bound.md](five-replica-bound.md). Everything below is over the reals. An ordinary real symmetric local-unitary invariant matrix acts on all the complex ket spaces in those notes. Site invariance also means invariance under simultaneous permutation of the four physical sites. It imposes no symmetry on the two-column factors of an unknown witness.

Write $R_i$ both for the equal-letter space of chart $i$ and its orthogonal projector. Put $P_i=R_i-P_{Z_i}$ where $Z_i$ is the spin span. Let $\mathcal M$ be the invariant real symmetric operators on $R_0$, extended by zero. Let $\Gamma_i$ permute whole slots and then transpose the capitals in the following table. Slot indices start at 0.

| $i$ | displayed word | slot order |
|---|---|---|
| 0 | aaaab | 01234 |
| 1 | aaaaB | 01234 |
| 2 | aaabA | 01243 |
| 3 | aaaBA | 01243 |
| 4 | aabAA | 01423 |

For $Y\in\mathcal M$ one has $\Gamma_i(Y)=R_i\Gamma_i(Y)R_i$. A permutation of equal letters on either side continues to fix the matrix, using the opposite side for transposed letters. Its restriction to any of these charts preserves the Hilbert–Schmidt norm before compression to $P_i$. Define
$$
 \begin{split}
 B_iY&=P_i\Gamma_i(Y)P_i,\qquad
 \mathcal T=\{Y\in\mathcal M:B_0Y=0\},\\
 \mathcal L Y&=(B_1Y,B_2Y,B_3Y,B_4Y,GY,D_a(W)Y,D_b(W)Y),\qquad
 L=\mathcal L|_{\mathcal T}.
 \end{split}                                                     \tag{1}
$$
Use the real Hilbert–Schmidt metric, taking orthogonal direct sums on tuples. All adjoints into $\mathcal M$ include its orthogonal projection. The orthogonal projection onto $\mathcal T$ is $Y\mapsto R_0 Y R_0-P_0 Y P_0$ on invariant symmetric operators.

By the exact support computation, $\dim\mathcal T=27564$. By [physical-kernel.md](physical-kernel.md), $\dim\ker L\ge2327$. The remaining task here is to prove the opposite inequality and to control the inverse through a selection of measurements $J$. The result of the checks is
$$
 \boxed{\ \operatorname{rank} L=\operatorname{rank} JL=25237,\qquad
               s_{25237}(JL)>1/4004.\ }                         \tag{2}
$$
Singular values are numbered from 1 in nonincreasing order. The chart components of $J$ have norms bounded by $1.001,1.42,0,1.001$, respectively. Its gauge and Euler components each have norm at most $1.001$. Thus even though no rows from chart 3 are needed in $J$, every equation in (1) is covered by the rank argument.

In particular suppose $r\in\mathcal M$ is orthogonal to the joint kernel. On $\mathcal T$ there is a solution
$$
                    (JL)^* y=-\operatorname{proj}_{\mathcal T}r,
                    \qquad \|y\|\le 4004\|r\| .                 \tag{3}
$$
Indeed $\ker JL=\ker L$ by (2). The Euler maps have norm at most $81/16$, because normalized trace is a contraction and $\|W\|\le (3/2)^4$. The gauge has norm at most one. Therefore
$$
 \| (J\mathcal L)^*\|\le
 \sqrt{(3+2(81/16)^2)\,1.001^2+1.42^2}<7.6 .
$$
The remaining error $r+(J\mathcal L)^*y$ is supported on $P_0$. It can be removed by a chart-zero correction of norm at most $(1+7.6\cdot4004)\|r\|$. This is a genuine range statement, independent of rounding in a proposed solution for $y$.

## 2. Defining the measured operator

In an orthonormal path basis at sorted label tuple $l$ let $o_l$ be the number of distinct placements of its physical labels and $d_l$ the product of the five local representation dimensions. A block $H_l$ occurring once at each placement contributes $o_l d_l\|H_l\|_F^2$ to the squared norm. If it is not invariant under the permutations of equal sites, take the average over this stabilizer before extending it. This reduces norm. The normalized single-block coordinates used below have the factor $\sqrt{o_l d_l}$ absorbed.

Let $e_{ac}$ for $a\ge c$ be the symmetric coordinate unit, equal to a diagonal matrix unit if $a=c$, and to $(E_{ac}+E_{ca})/\sqrt2$ otherwise. Use $m$ orthogonal repeats of the same matrix unit divided by $\sqrt m$ when a block has multiplicity $m$. These repetitions are in a direct sum. The coordinate embedding before all changes of frame is isometric, with norm at most $\sqrt2$ for a selection in which an entry can occur twice. Every subsequent matrix in a supplied array is interpreted as an exact dyadic number. Free choices of test matrices do not need to be exact singular vectors or exact members of a symmetry sector.

**Source map $K:\mathbb R^{27564}\to\mathcal T$.** Read the chart-zero frame $T_l$ from zero_frame.npz. Within each constituent of size $n$ use the $n$-square matrix from U0.npz, repeated $m$ times. The block diagonal result is $D_l$. Call the first $s$ columns of each repeat marked, where $s$ is the second entry of its info0.npz record. Use the coordinates $e_{ac}$ with $c<s$, starting at zero. Apply congruence by $T_l D_l$, divide by $\sqrt{o_l d_l}$, average and extend, then project onto $\mathcal T$. This defines $K$ even if the marked columns have small errors.

**Transpose measurements.** Define each $J_i^*$ on selected coordinates in the same manner. For chart 1 take only the last $n-s$ columns in U1.npz, and for charts 2 and 4 take the supplied rectangular $V$'s in test2.npz and test4.npz. Use $T_l$ from the corresponding v-file. Select lower-triangular units by the two indices in specs.npz. Replace the final source projection with congruence by $P_i$. In this construction $J_i$ acts on already compressed $B_iY$.

| chart | active sorted tuples | distinct placements summed | rows | repeats beyond the first |
|---|---:|---:|---:|---:|
| source | 150 | 1478 | 27564 | 0 |
| 1 | 106 | 1118 | 66417 | 0 |
| 2 | 112 | 1172 | 26907 | 7 |
| 4 | 2 | 5 | 259 | 0 |

**Euler and gauge measurements.** Read the four-slot frames in L0.npz. For an invariant output field, use its sorted representative multiplied by $\sqrt{o_l d_l}$. Compress with the frame and, on each constituent, sum the $m$ diagonal repeats divided by $\sqrt m$. Keep all matrix units for the Euler measurements, since these two output fields need not be symmetric. For the gauge retain the symmetric coordinate units. Its output has four physical slots but five qubits. Branch each ordinary qubit label of length five to its prefix of length four, extending the four-slot frames by zero on other paths. Group branches and their repeats according to eq_plan.npz, as in eq_direct5.targets. This gives the gauge frame before row selection. Finally use the individual row lists in that file. The numbers of rows kept for $G,D_a(W),D_b(W)$ are $6264,4482,3869$.

The frame checks below show $\|T_l^\top T_l-I\|_2,\|D_l^\top D_l-I\|_2<10^{-7}$ and the same bound for each concatenated Euler or gauge frame. Thus $\|K\|\le1.001$, and the component bounds for $J$ follow by the direct-sum construction. For arbitrary input outside the relevant invariant output space, first project orthogonally onto it. This convention leaves all measurements on (1) unchanged.

## 3. Computing the entries

The target to be approximated is $A=JLK$. The local models, normalizations and prefix inclusions in path_algebra5.py are certified as in [replay-five.md](replay-five.md) and [physical-kernel.md](physical-kernel.md). We first describe the contractions omitting the final source and target projections. Section 4 bounds the effect of reinstating them.

For a transpose chart use the orthogonal crossing between ordinary and mixed matrix units on each of the five site axes. Both bases use their normalized Hilbert–Schmidt coordinates, so no representation dimension remains in this contraction. The local table crossing(d,5,c) maps mixed to ordinary. Take its transpose. At the source act first on the ket columns by the indicated slot order. As explained in [physical-kernel.md](physical-kernel.md), the ordinary matrix stored at diagram index $\pi$ represents the inverse word, so use its **transpose** for the ket permutation. This matters in chart 4.

At one site and fixed labels, index the crossing by $(u,u'),(v,v')$ with the target first. Reshape it to a symmetric matrix with indices $(u,v),(u',v')$. wire_local5.component groups identical nonzero rows and checks that both indices can be recovered by duplicating the indicated rows and columns of a small symmetric matrix $M_j$. This is an equality on the rounded table. Any change due to entry rounding is bounded on the whole table, before the grouping.

Fix sorted source and target label tuples $l,h$. For one relative placement let $X,Y$ denote the source and target ket columns in one repeat, including the slot and site permutations. For the product of the five lists of groups put
$$
 K_{t,r,a}'=\sum_{(u,v)\in t}Y_{ur}X_{va},\qquad
        J'=(M_1\otimes\cdots\otimes M_5)K'.
$$
The action is on index $t$. For source indices $a,c$, target indices $r,s$, put $w_{ac}=1$ on the diagonal and $\sqrt2$ off it. The required contraction is
$$
 \frac{w_{ac}w_{rs}}2\sum_t
      \left(K'_{t,r,a}J'_{t,s,c}+K'_{t,s,a}J'_{t,r,c}\right).      \tag{4}
$$
This follows by expanding the two symmetric units and using symmetry of the reshaped matrix. Sum over repeats and divide by the square root of the product of repeat counts. The remaining placement weight is $b/\sqrt{o_l o_h}$, with $b=24/\prod m_{jk}!$ for coincident source-target label pairs of counts $m_{jk}$. The routine pairs visits one representative of each simultaneous orbit, sorting the target within ties of the source. Equivalently one may sum over all ordered pairs and divide by $\sqrt{o_l o_h}$ after stabilizer averaging.

For the two Euler maps the source ket columns on the left and right of the symmetric coordinate units are acted on by $(S,SW)$ for $D_a(W)$ and $(I,W)$ for $D_b(W)$. Here $S$ swaps the final pair of whole slots. The products commute and $SW$ has factors $F_j-I/2$ and qubit identity. The unprojected gauge uses $(S,S)$. For each sorted target $h$ apply the prefix inclusions to the source columns, then compress with the appropriate target frame. In the gauge do not branch the qubit label. Sum over every compatible placement of the source, with factor
$$
                  \sqrt{\frac{o_h d_l}{o_l d_h D}},
       \qquad D=162\ \text{for Euler},\quad D=81\ \text{for gauge}.
$$
Indeed the normalized partial trace is adjoint to tensoring with $I_D/\sqrt D$. Taking the pairing of a normalized source block with the lifted target gives this factor. In assignments one sorts child labels within each tie of the source, sorts the child, and then visits the distinct placements of the parent under the child's stabilizer. These are exactly all placements for this fixed child.

For the gauge subtract the scalar part in its last qubit. On the packed symmetric output this is multiplication by $I-EE^\top$. In each branch from four-slot label $k$ to five-slot label $q$, the diagonal subblock embedding has coefficient $\sqrt{\dim(q)/(2\dim(k))}$. The code checks that each branch occurs once. The embedding is isometric by the dimension sum for the two-dimensional last qubit. To see the projection formula even for approximate frames, denote the normalized physical embedding of the additional qubit by $I_Q$. The synthesis of the extended tests composed with $E$ is $I_Q$ times the original synthesis. Conversely $I_Q^*$ applied to an extended test drops cross-branch units and contracts each diagonal unit by the same coefficient. This follows by the prefix rule, since the frame in each branch is the original frame extended by zeros and the repeat counts match. The packed projection thus commutes with synthesis. No exact orthogonality of the supplied frames is required.

## 4. Enclosing the measured rows

Use round-to-nearest binary64 arithmetic as in [split-arithmetic.md](split-arithmetic.md). Write $u=2^{-53}$, $\gamma_k=ku/(1-ku)$, and use direct products, allowing fused operations. Arithmetic/error figures here are upper bounds. Norm bookkeeping uses positive sums or sums of squares padded above their summation errors. For instance the factor 1.0001 in fro and fn suffices for fewer than $5\cdot10^8$ entries. Use $\beta(H)=\sqrt{\||H|\|_1\||H|\|_\infty}$ as an upper bound on $\||H|\|_2$. The displayed short decimal safety factors also cover rounding in the bounds themselves. Absolute guards of order $10^{-100}$ to $10^{-60}$ cover any effect from subnormal numbers. All entries are finite and the exact grid products in sparse_mul use a grid at least $2^{-400}$. No near-zero number is assumed to vanish in the exact operator.

### Frames, supports and the projection cost

The code frame_guard5 uses the exact pivot equations of the spin-support proof. In orthonormal paths let $A_l$ extend the selected equal-letter rows, and let $B_l$ be the extension of the spin pivots with identity rows on the spin pivot set $P$. Thus $B_l$ has least singular value at least one when nonempty. With path weights $w$, the integer extension $E_0$ and the pivot equations $C,d$ of that proof, the entries of the first extension are
$$
       (A_l)_{ij}=\sqrt{w_i}(E_0)_{ij}/(a_j\sqrt{w_{I_j}}).
$$
For the second, multiply $A_l$ by a matrix having identity on the pivots and entries $\sqrt{w_{I_q}} C_{qp}/(d_q\sqrt{w_{I_p}})$ on the remaining rows. These individual factors have entrywise error at most $8u$ relative, by the checked integer bounds. Their product uses the split sparse dot bound of [split-arithmetic.md](split-arithmetic.md), with an additional $18u\beta(A_l)$ times the Frobenius norm of the second factor. Ordinary products of sparse matrices with left row width $w_0$ use $\gamma_{w_0+1}\beta(X)\|Y\|_F$. The function iso tests the orthonormality defects in §2 the same way.

For each active sorted tuple, the following are the tests in gap_build5.frames.

* The equal-letter defect $\|T_l-A_l T_l[I,:]\|_F$ is below $8\cdot10^{-13}$. The rounding allowance for forming $T_l D_l$, including any selected columns, is below $3.1\cdot10^{-12}$.
* The marked source columns $X$ of $T_lD_l$ satisfy $\|X-B_l X[P,:]\|_F<9\cdot10^{-13}$. For target columns $Y=T_lD_l$ the test is $\|B_l^\top Y\|_F<5.1\cdot10^{-8}$, interpreted as zero if there are no spin columns. In particular these bound $\|P_0 X\|_2$ and $\|P_{Z_i}Y\|_2$, respectively.
* On every stabilizer element $g$, intertwine tests $gT_l$ against $T_l U$, where $U$ is a direct sum of matrices $S\otimes I_n$ on the repeats. Both $S$ and the frames are dyadic choices. The tests give $2.01\|gT_l-T_l U\|_F+1.01\max_S\|S^\top S-I\|_F<5\cdot10^{-13}$ using upper bounds on these norms. Each product with $U$ has at most three terms per entry. Because the repeated test matrices commute with $U$, the change due to stabilizer averaging is at most $10^{-12}$ in normalized operator-on-coordinates norm, including a possible repeated measurement.

Consequently omitting the source projection changes the source map by less than $4\cdot10^{-12}$ in norm. Indeed compressing onto $R_0$ costs at most $2.1\cdot8\cdot10^{-13}$. Every embedded source unit has at least one marked index. Split a general source matrix $H$ as $P_m H+(I-P_m)H P_m$ for the coordinate projector $P_m$ on the marks. Removing the double $P_0$ term costs at most $2.1\cdot9\cdot10^{-13}$. For each target, the leakage from $P_i$ is bounded on the columns by the sum of the equal-letter and spin errors, using $\|D_l\|_2<1.001$. The two-sided cost is below $2\cdot10^{-7}$ including multiplicity. These bounds apply directly to the full averaged source and target maps because the label blocks are orthogonal in the normalized metric. Use $\|\Gamma_i\|=1$ and the Euler and gauge bounds in §1 when composing.

### Changes of local basis

The orthonormal small matrices are given by signed square roots of rationals. The routine rad truncates to 64 binary places then rounds to binary64, with absolute error below $2u$ for entries of magnitude at most one. Thus a local orthogonal crossing of order at most 103 changes by at most $206u$ in norm. The product of the five changes costs less than $1.3\cdot10^{-13}$. This bound applies before extracting any subblock. For the whole-slot permutations and the two Euler actions on ket columns, a factor has size at most six, entry error at most $4u$ including the indicated differences, and norm bound $g_j$ of 1 or $3/2$. One axis action has error at most
$$
      \big(24u+\gamma_8\sqrt6(g_j+24u)\big)\|X\|_F .
$$
In five actions use $400u\,g\|X\|_F$ where $g=\prod_jg_j$. The source frame used here has Frobenius norm below 16.1. Including the rounding of $T_l D_l$, the column perturbation is below $4\cdot10^{-12}g$.

For clarity one can now charge $10^{-10}\sqrt{o_l o_h}$ per source-target label pair for the transpose computation. Apart from the projections already charged, a single placement in normalized coordinates has two column errors on each side, each below $4\cdot10^{-12}$, two stabilizer costs below $10^{-12}$ each, and the crossing error above. Allow $1.42$ for repetitions and $1.001$ for individual near-isometries. The sum of placement counts is at most $o_l o_h$. For each Euler or gauge component use $3\cdot10^{-10}\sqrt{o_l o_h}$. Here the column and stabilizer costs act only on the source, multiplied by at most $81/16$. The prefix extraction is contractive, $d_l\le D d_h$, and there are at most $o_l$ assignments for fixed $h$. The weight of §3 therefore gives the indicated orbit factor. In both estimates the repeated coordinates have already been included by the normalized direct sums, and no factor for the dimension of a coordinate block is needed.

The norm of a block operator is bounded by the square root of the sum of squares of the individual block operator bounds, by Cauchy–Schwarz. The total source orbit count is at most 1875. Use 3888 for each transpose target and 768 for each Euler or gauge target, as checked in elementary. This gives less than $2.8\cdot10^{-7}$ for a transpose and $3.7\cdot10^{-7}$ for each other component.

### Rounding the contractions

In row_bound5.term, let $X_t,Y_t$ be the lists of source and target rows used in group $t$ of (4), of length $d_t$. The Frobenius error of the first collection of products is bounded by
$$
   E=1.001u\left(\sum_t(d_t+2)^2\|X_t\|_F^2\|Y_t\|_F^2\right)^{1/2}
$$
with an absolute guard, since $d_t\le1000$. Let $a,b$ bound the computed norms of $K',J'$, and $\beta'=\prod_j\|M_j\|_F$ with guarded norms. For $J'$ the bound is $H=1.002\beta'(E+100u a)$ plus a guard. Indeed there are either five successive small actions of order at most six or a dense product of order at most 32 after forming the Kronecker product. Using absolute matrices for all error terms gives the stated product of Frobenius norms. The error allowance for (4) before the placement and repeat weight is
$$
 4.1\big[(N+320)u\,ab+(a+E)H+bE\big]+10^{-80},
$$
where $N\le8000$ is the group count. Each of the two reshaped products in (4) has full Frobenius error bounded with $ab$ by the direct dot rule. Selecting entries duplicates at most twice, and $w_{ac}w_{rs}/2\le1$. This explains the factor 4.1. There are at most $24\cdot3\cdot3=216$ summands for a single coordinate. The 320 allowance covers their additions and the scalar weights, including root and division errors. Sum the bounds with the absolute weights for each constituent pair, and sum their squares across disjoint row and column blocks.

In eq_guard5.resume the products are $H^\top V,H^\top U$ of the target repeat with the extracted left and right ket columns. Use $x=1.001(n+2)u\|H\|_F\|V\|_F$, and $y$ with $U$, for $n$ rows. If $a,b$ bound the norms of the computed products, the allowance for all normalized units at this repeat and placement is
$$
   2.1\,w\big[(a+x)y+bx+300u\,ab\big]+10^{-75}
$$
with placement weight $w$ as in §3. Expansion consists of two products of entries, followed by selection and scaling. Across repeated source copies the sum of products of the Frobenius norms is bounded by the product of the concatenated norms. The same summand count of 216 applies, and the remaining scalar operations fit in the 300 allowance. The gauge scalar projection adds $30u$ times the computed pre-projection norm. Each embedding row has at most one entry and each column at most two, with exact coefficient error bounded relatively by $3u$ and exact embedding norm one. This accounts for both sparse products and the subtraction. The output selections have no repeated indices within an equation family.

The rebuilt rows use a discard threshold $2^{-40}$. The total cost is at most $2^{-40}\sqrt{108198\cdot27564}<6\cdot10^{-8}$, even charging every entry. The checker separately requires the arithmetic bounds below $2.9\cdot10^{-6}$ on each transpose and $9\cdot10^{-7}$ on the three gauge and Euler families together. The earlier comparison route instead tests the sum of arithmetic error and Frobenius distance to the stored rows, below $3\cdot10^{-6}$ on each transpose and $10^{-6}$ for the other equations together. Either route, summing distinct component errors in quadrature and using the triangle inequality within each component, gives
$$
                  \|A-\widehat A\|_2<10^{-5}.                      \tag{5}
$$

## 5. The rank step

Append **arbitrary** rows $F$ of height 2327. The check uses four groups with disjoint column supports plus 83 common rows. In guard_tiles5.py the small metadata files and the index tests specify the assembled matrix $F$ and all column partitions. Its rank or agreement with any proposed kernel vectors is immaterial. Seek a factor $C$ of
$$
             \widehat A^\top\widehat A+F^\top F-\tau I,\qquad
                 7.49\cdot10^{-8}<\tau<7.51\cdot10^{-8}.
$$
The lower triangular part of this matrix is divided into 36 blocks. Each proposed $C$ is simply an array of dyadics. The check subtracts the corresponding row products of $C$, using blocks of at most 1024 terms for each product, and at most 200 additions per output entry. It weights off-diagonal squared residuals by two. No accuracy assumption about factorization or triangular solves enters the verification.

The norm checks require $\|[\widehat A;F]\|_F^2,\|C\|_F^2<13000$ and computed Frobenius defect below $10^{-10}$, with slack for the positive sums. For each entry, the same absolute sum of products would be obtained by concatenating the row lists and taking absolute values first. The accumulated rounding error is thus bounded by $\gamma_{1250}$ times the Frobenius norm of that absolute product plus the diagonal shift in the same estimate. Use $\||X|^\top |X|\|_F\le\|X\|_F^2$ and $\|\tau I\|_F<1$. The resulting defect is at most
$$
          10^{-10}+\gamma_{1250}(26001)+10^{-100}<4\cdot10^{-9}.
$$
This proves a squared lower bound $7\cdot10^{-8}$ on the augmented row operator. On $\ker F$, of dimension at least 25237, this is a bound on $\widehat A$ itself. By (5) and the variational characterization of singular values,
$$
       s_{25237}(A)\ \ge\sqrt{7\cdot10^{-8}}-10^{-5}>1/4000 .
$$
Now $A=JLK$, $\|K\|\le1.001$, and $\operatorname{rank} L\le25237$. This proves (2) and hence (3). In particular the full joint kernel of the Gram, gauge and Euler equations has dimension exactly 2327. This conclusion by itself does not assert the sign of the Werner test.

## 6. Comparison record

The direct comparison run used the same row specification and regenerated the entries of (4) before subtracting the stored, factored rows. The following are rounded-up Frobenius bounds. The first two columns of errors are separate from the frame and projection bounds of §4.

| part | difference | arithmetic allowance | record |
|---|---:|---:|---|
| chart 1 | 1.15e−10 | 2.09e−9 | row_bound5.log |
| chart 2 | 1.76e−12 | 2.50e−9 | row_bound5.log |
| chart 4 | 1.34e−14 | 5.34e−9 | row_bound5.log |
| three ordinary outputs | 2.30e−13 | 4.67e−11 | eq_guard5.log |

The frame bounds are in frame_guard_checked5.log and the row counts in gap_structure5.log. For the original factor in guard_tiles5.log, the two squared norms were below 12092 and the computed residual norm below 8.68e−14. The largest number of accumulated batches was 105. The replay below constructs fresh rows and a new factor instead of distributing those multi-gigabyte arrays. The arithmetic argument applies whether the diagonal shift is subtracted before or after the factor products.

## 7. Reproduction

Extract four-replay.zip, four-measure.zip, four-frames.zip, four-fill-a.zip and four-fill-b.zip in a single clean directory. Use the environment of [physical-kernel.md](physical-kernel.md), with assertions enabled, one BLAS thread and ample space for temporary rows and triangular factors. Run

    python -B -u verify_physical5.py
    python -B -u gap_build5.py

The first command rebuilds the exact supports and the kernel lower bound. The second regenerates the measured rows and a fresh approximate factor, then bounds the defect. No solver output is accepted as a rank decision.
