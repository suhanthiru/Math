# The four-copy qutrit Werner endpoint

> **Proof draft pending outside review.** The [same-project replay](four-replay-report.md) has passed and supersedes the progress notices below. The arbitrary-copy problem remains open.

28 December 2026. **Computer-assisted proof draft.** The original comparison run and signed repair checks have passed under the stated arithmetic model. A fresh reconstruction from the compact inputs is in progress. Independent review is requested.

## 1. Statement and proof strategy

For $C$ on $(\mathbb C^3)^{\otimes4}$, set $p=\|C\|_F^2$ and
$$
       q_4(t,C)=\sum_{J\subseteq\{1,2,3,4\}}(-t)^{|J|}
                             \|\operatorname{Tr}_J C\|_F^2 .
$$
The conclusion is
$$
            q_4(1/2,C)\ge0\qquad
               \text{for every complex }C\text{ of rank at most two}.       \tag{1}
$$
The range and co-range may differ. The five slots used below are replicas of two-column factors, with four physical sites per slot. They do not stand for five copies of a Werner state.

The method uses equalities valid at a negative global minimum. A signed combination of those equalities and positive tests is computed with small error. A small error alone would provide only an interval short of the endpoint. To remove it, this proof uses two additional facts.

* The entire error is orthogonal to an explicitly described kernel. The exact kernel dimension is forced by the two rank bounds of [physical-kernel.md](physical-kernel.md) and [measured-equations.md](measured-equations.md).
* The same argument gives an inverse bound on the orthogonal complement. The correction it allows fits within the strict signs on the complementary subspaces of [spin-supports.md](spin-supports.md).

This is a computer-assisted argument. The computations use exact small diagram models, checked integer relations and forward error bounds under the binary64 arithmetic model specified below. The proof does not require exactness of an optimization algorithm, any assumption about the set of all zeros of (1), or a lower bound on the magnitude of a putative negative minimum.

## 2. Why a signed equality suffices

Use the equations and right-product convention of [five-replica-bound.md, (2)](five-replica-bound.md). Briefly, write $C=AB^*$ with two columns and flatten $A,B$ into $a,b$ in $K=(\mathbb C^3)^{\otimes4}\otimes Q$, $Q=\mathbb C^2$. Let $W=F_Q\prod_{j=1}^4(I-F_j/2)$ on two slots, with $F$'s the separate swaps, and let $S$ swap the two whole slots. The expectation of $W$ on $a\otimes b$ is $q_4(1/2,C)$, and that of $F_Q$ is $p$.

If the minimum of $q_4(1/2,C)/(2p)$ is $-\mu<0$, normalize to $p=1/2$, $A^*A=I/2$, $B=2C^*A$. This is possible also at rank one by extending the range to a plane. Then $a,b$ are unit vectors. The form of $W+2\mu F_Q$ is nonnegative on every product of two vectors, including when $AB^*=0$. It vanishes at the chosen pair, so the two positive contractions annihilate $a$ and $b$, respectively.

For $r=4,5$, write $X_r=(aa^*)^{\otimes(r-1)}\otimes bb^*$. On $r$ slots use $W,S,F_Q$ on the final two. Let $s=\sqrt{162}$,
$$
 C_a Y=\operatorname{Tr}_r(SYS)/s,\quad
 C_b Y=\operatorname{Tr}_r Y/s,\qquad
 D_i(M)Y=C_i(YM),\quad i=a,b.
$$
Let $G$ trace only the last physical systems of $SYS$, divide by 9 and remove the scalar part in the surviving last qubit. Then
$$
 \begin{gathered}
 GX_r=0,\qquad \langle W,X_r\rangle=-\mu,\qquad
 D_a(W)X_r=-\mu C_a X_r,\qquad
 D_b(W)X_r=-2\mu D_b(F_Q) X_r .                                \tag{2}
 \end{gathered}
$$
The $a$-trace formula uses the qubit marginal $I/2$. In particular $C_a X_5=X_4/s$. The inner product is the real part of the Hilbert–Schmidt pairing.

Use the five permutations and transposes $\Gamma_i$, projectors $R_i,P_i$, and invariant symmetric space $\mathcal M$ of [measured-equations.md](measured-equations.md). Use $\gamma_i$ for the corresponding short transformations on $aaab,aaaB,aabA,aaBA$, respectively. For four equal input slots use $\gamma_1,\gamma_3$ on $aaaA,aaAA$. In all these expressions the capital letters are whole transposed slots. Write $\Pi$ for projection of a coefficient onto $\mathcal M$. All supplied coefficients are real local-unitary and site invariant after the indicated averaging. On five slots $\Pi$ then takes the symmetric part and restricts to $R_0$, leaving expectations on $X_5$ unchanged. Define
$$
\begin{split}
 L_4 &= G^*F_4 + D_a(W)^*j + D_b(W)^*k+\sum_{i=0}^3\gamma_i^* L_i,
       & U_4 &=\gamma_1^* U_1+\gamma_3^* U_3,\\
 V_4 &= C_a^*j+2D_b(F_Q)^*k,\\
 \mathcal R &=\Pi\left[W/b_0 + G^*F_5-D_a(W)^*g + D_b(W)^*h
              +C_a^*L_4+C_b^*U_4+\sum_{i=0}^4\Gamma_i^*V_i^{(5)}\right],\\
 H &= -2b_0D_b(F_Q)^*h, &
 A_{\rm wide}&=(b_0/s)(g-V_4)+G^*F_{\rm wide}-\eta_{\rm wide}W .
\end{split}                                                       \tag{3}
$$
Take symmetric parts on slots tested on projectors. The indices on the gauge terms specify their slot count. The superscript distinguishes five-slot Gram terms from the four-slot Euler coefficient $V_4$. Here $b_0>0,\ \eta_{\rm wide}\ge0$.

It suffices to obtain $\mathcal R=0$, with $L_i,U_i,V_i^{(5)}\preceq0$ and the sum of the two upper bounds for $H,A_{\rm wide}$ strictly below one on the corresponding first-letter symmetric spaces. Indeed all the partial transposes of the products $X_r$ and of $s C_b X_5$ are positive. Equation (2) on four slots gives $\langle L_4+\mu V_4,X_4\rangle\le0$. Now on five slots
$$
 0=b_0\langle\mathcal R,X_5\rangle\le
 \mu\left[-1+\langle H,X_5\rangle+(b_0/s)\langle g-V_4,X_4\rangle\right]
 \le\mu\left[-1+\langle H,X_5\rangle+\langle A_{\rm wide},X_4\rangle\right]<0 .
$$
The last upper estimate uses $\langle W,X_4\rangle=-\mu$ and $GX_4=0$. This contradiction requires no bootstrap in $\mu$.

## 3. Exact range compatibility

Use the projected signs described next. Each $V_i^{(5)}$ is supported on $P_i$. Every four-slot Gram is compressed on both sides away from the span of the corresponding short spin kets. Those kets are obtained by deleting one ordinary $a$ from the five-slot spin kets for $L_i$, or deleting the ordinary $b$ for $U_i$. Larger short spans are allowed provided they contain these deletions.

Let $Y\in\mathcal T$ lie in the kernel of (1) of [measured-equations.md](measured-equations.md). Then
$$
                            \langle \mathcal R,Y\rangle=0 .        \tag{4}
$$
For $W$ take $s$ times the trace of $D_b(W)Y$. The five-slot gauge and Euler terms vanish by their defining equations. So do the short gauge and Euler equations on $C_a Y$. To see this, perform the trace deleting one of the first three $a$'s instead, using permutation symmetry on the first four slots on both sides. This trace commutes with the two-slot operation on the last $a,b$ and with the gauge, up to the output slot order and the same normalizing factors. The five-slot sign terms vanish because $P_i\Gamma_i(Y)P_i=0$.

For the short sign terms the adjoint of the normalized trace inserts an identity on a slot and divides by $s$. After the given permutation and transpose it still inserts an ordinary identity. For $L_0,L_1,L_2,L_3$ the resulting charts are respectively $0,1,2,3$. For $U_1,U_3$ they are $2,4$. The lifted matrix kills each spin ket there, since the deleted slot factors off each generating ket. Therefore after compression to the equal-letter space it is supported on $P_i$, proving the remaining assertions in (4). These statements are linear on all kernel elements, including signed operators which need not arise as derivatives of spin kets.

## 4. Choosing the tests

The scalar $b_0$ is the stored dyadic scale, approximately 32803.576822186624. The files L0 through L3, U1 and U3 use the four-slot Gram convention of [replay-five.md](replay-five.md) and [two-extra-cuts.md](two-extra-cuts.md). Each supplied factor $K$ defines $-KK^\top$, repeated in the indicated direct sum, transported by the local frame, averaged on coincident labels and divided by $\sqrt{d_l}$. Here $d_l$ is the product of the local representation dimensions, and $o_l$ below is the count of distinct physical-site placements. Then project off the short spin span. These operations preserve nonpositivity.

The short spans can be generated as in [spin-supports.md, §§2–4](spin-supports.md) with four slots. For the words $aaab,aaaB,aabA,aaBA,aaaA,aaAA$ use respectively $3,4,2,3,3,2$ ordinary copies of the active tensor after the rotations there. For a single active site use four in all cases. On spectators take the symmetric spaces of equal letters. The four-slot calculation only needs containment of the generating kets. This follows by the scalar qubit marginal on the active tensor, and the alternating contractions of that proof. In short_spin5.py the integer basis is reduced by modbasis, with its integer pivot identity checked in full. If $B$ denotes the resulting basis scaled in orthonormal paths with identity on the pivots, then $\|P_Z M\|_F\le\|B^\top M\|_F$. For a frame $T$ the loss on one side of the Gram is at most
$$
   \|T\|_2\left(\sum_{\rm repeats}
      \|B^\top T_{\rm rep}K\|_F^2 \|K\|_F^2\right)^{1/2}
$$
in the normalized single-placement metric. This uses disjoint column ranges before multiplying by $T^\top$. The program checks $\|T\|_2<1.001$, evaluates the products with the split and ordinary sparse bounds of the companion notes, and sums squares with multiplicity $o_l$. Count both sides of the projection. The six short signs together cost less than $8\cdot10^{-16}$ in Hilbert–Schmidt norm. The adjoint trace lift is isometric before the final projection.

For the arbitrary multipliers use signed_lower5.prepare. It takes the old multipliers and adds the indicated increments of the stored array y, then writes the resulting binary64 arrays. These final entries themselves can be used as exact dyadics, before stabilizer averaging and qubit scalar removal. There is no accuracy requirement on this choice. In particular recomputation of $g,h$ is followed by recomputation of both upper tests. With these multipliers the required bounds are
$$
              A_{\rm wide}\preceq0.781 I,\qquad H\preceq0.051 I.   \tag{5}
$$
Only the wide test in (3) is used. The extra small-parameter test in the common checking code may be ignored. The short spin projections do not occur in either member of (5).

### Five-slot signs

Fix a chart and a sorted label tuple. Use the dyadic frame $T$ in that chart. Write $R,Z,P$ for its equal-letter projector, its spin subspace and the complementary projector, respectively. The frame has $\dim R$ columns. The code checks all tuples of positive dimension. When $\dim R=\dim Z$, take zero. Otherwise the operator for this tuple, **before** stabilizer averaging and extension by permutations, is
$$
                  P T H_l T^\top P /\sqrt{o_l d_l} .               \tag{6}
$$
The symmetric dyadic proposal $H_l$ is formed in signed_leak5.gram and signed_sign5.projected. The proposal uses repeated blocks and two projected solves to reduce unwanted components. Only the final matrix and its checks enter the proof. Use $B$ for a basis of $Z$ in orthonormal paths whose pivot rows are diagonal with entries in $[1,2)$. Write $C$ for a dyadic approximation of $B^\top T$. If $Z=0$, take a matrix with zero rows.

The checks bound $g=\|T^\top T-I\|_2,\ d=\|(I-R)T\|_2$ by $10^{-7}$ each. Thus $RT$ maps onto $R$, and
$$
  \|RTT^\top R-R\|_2\le g+d^2.
$$
For a unit vector $z$ in $P$, this implies
$$
 \|T^\top z\|^2\ge 1-g-d^2,\qquad
 \|CT^\top z\|\le(g+d^2)\|B\|_2+1.001\|C-B^\top T\|_2<0.002 .       \tag{7}
$$
For the latter estimate the program stores the approximation as $C+D$ and includes the full norm of the low part $D$, as well as the error bound for $C+D$. In each block a proposed Cholesky factor $K_l$ passes
$$
 \|-H_l+4\cdot10^{-7} C^\top C-1.65\cdot10^{-7}I-K_lK_l^\top\|_F
                         <4\cdot10^{-9}.                          \tag{8}
$$
Consequently (6) is bounded above on $P$ by
$$
                  -1.60\cdot10^{-7} I/\sqrt{o_l d_l}.             \tag{9}
$$
Indeed subtract $4\cdot10^{-7}(0.002)^2$ from $(1.65\cdot10^{-7}-4\cdot10^{-9})(1-10^{-7}-10^{-14})$. The spin spaces are equivariant under site permutations, so the same bound holds after averaging. For an invariant perturbation the normalized Frobenius norm on any one tuple, including $\sqrt{o_l d_l}$, is bounded by its full Hilbert–Schmidt norm. Hence a correction supported on $P_i$ of Hilbert–Schmidt norm below $1.60\cdot10^{-7}$ preserves every sign in that chart.

When evaluating the pullback, one can use the unprojected dyadics $T H_l T^\top$ with a bounded error. Terms outside $R$ do not contribute, since $\Gamma_i(\mathcal M)$ is supported on $R$. The remaining two-sided cost in normalized coordinates is at most
$$
       2\|T\|_2\|P_Z T H_l\|_F\le 2.01\|B^\top T H_l\|_F .
$$
In particular a small computed leakage is used only to bound the error in the equality. The exact signs are defined using the actual spin projectors in (6).

## 5. Arithmetic of the signed test

Use the assumptions and error estimates of [replay-five.md](replay-five.md), [split-arithmetic.md](split-arithmetic.md) and [measured-equations.md, §4](measured-equations.md). The short tests, prefix lifts and the two upper tests reuse the corresponding routines. Their frames are projected onto the exact symmetric power of the first $r-1$ slots. The total dimension check and metric deviation below $10^{-7}$ ensure completeness. In particular divide each positive upper estimate on a compressed test by $1-10^{-7}$ in passing to the underlying space, using the conservative rational comparisons in verify_signed5.first.

The following details cover the extra checks for (6)–(8).

* In tight_spin5.exact_basis use the same integer pivot and equal-letter extensions as in the row calculation. For selected weight $w_i$ let $z_i$ be the power of two with $z_i^2\le w_i<4z_i^2$. In the first extension replace the denominator $\sqrt{w_i}$ of its selected column by $z_i$. In the second use $z_q/z_p$ in place of the ratio of square roots. Their product is a basis with pivot entries $\sqrt{w_p}/z_p$. Positive roots are truncated on a $2^{-112}$ grid, reciprocals are rational, and both are split by rounding the number and then its residual to binary64.
* To multiply pairs $x+y,a+b$, keep $Z=\operatorname{fl}(xa)$. Round $x,a$ to 25 leading bits, denoting the results by $X,A$. The low part is the computed sum of $XA-Z,(x-X)a,X(a-A),xb,ya$. The first product and its subtraction are exact by the bit count and the factor-two subtraction rule. The same rule applies to $x-X,a-A$. Here the small tails are bounded by $5\cdot10^{-15}$ times the leading parts, checked again on each returned pair. The two single differences are at most $2^{-24}$ relative, and the omitted product $yb$ costs at most $25\cdot10^{-30}|xa|$. Thus even $20u\cdot 2^{-22}|xa|$ bounds the rounding in the low sum and its products. A relative $2\cdot10^{-21}$ covers two such stages and the initial root or reciprocal errors. Integer inputs before the power-of-two scalings are checked below $2^{53}$.
* For two sparse pairs $(X,Y),(V,W)$ split the high matrices as $X=U+H,\ V=T+K$ on the grids of frame_guard5. The leading $Z=UT$ is exact. Form $P'=UK+HV+YV+XW$. Each product is bounded by the left absolute-matrix norm $\beta$ times the right Frobenius norm, with row-width rounding as in the measured-row proof. The omitted $YW$ is bounded separately. With $a=\operatorname{fl}(Z+P')$, take the second part $\operatorname{fl}(\operatorname{fl}(Z-a)+P')$. The exact difference $Z-a$ has norm at most $2\|P'\|_F$ by nearest rounding. Thus $7u\|P'\|_F$ covers these two residual additions. The program propagates prior input errors through both factors. This gives enclosures for $B$ and for $C+D$. To bound leakage the high product $CH_l$ uses split dots and $DH_l$ a sparse direct product.
* For (8) the product $C^\top C$ uses the sparse row-width bound. If $K_l$ has order $n<5000$, the cost for $K_lK_l^\top$ is at most $\gamma_{n+1}\|K_l\|_F^2$. The program adds scalar, shift and subtraction allowances and checks the Frobenius defect. The Cholesky and projection solves need no backward stability assumptions.

In signed_cross5.raw the input to each of the four transposed crossings has normalized blocks $T H_l T^\top/\sqrt{o_l}$. The split product and averaging bounds apply directly. A division allowance $4u\|H_l\|_F$ in normalized coordinates includes the scalar root. The crossing is orthogonal in the global norm. Pass the input assembly error unchanged and charge $3u$ times the input norm bound for the crossing, using the compensated crossing proof. Compress into the ordinary symmetric frame with the rotated ket columns for the indicated slot order. Divide by $\sqrt{d_l}$ on the ordinary side. The global assembly and crossing error is multiplied by 1.004 for the compression. The local compression errors are combined in quadrature with weights $o_l d_l$.

In chart zero directly evaluate the congruence of $H_l$ by $T^\top f_l$, where $f_l$ is the ordinary symmetric frame. The product of frames uses split sparse multiplication. Stabilizer averaging of this contribution may be delayed until after summing the residual because all other exact terms are invariant. This last averaging only reduces the bound.

The final compressed center is the sum of the unscaled terms of (3), with the term in $W$ divided by $b_0$. Use the weighted Frobenius norm of the center plus the weighted Frobenius bound for its local errors, and add the global crossing, assembly and spin-projection bounds. The factor 1.005 in signed_cross5.total covers the inverse metric cost $1/(1-10^{-7})$, norm bookkeeping and the small roundings in combining the bounds. The required check is
$$
                         \|\mathcal R\|_F\le1.25\cdot10^{-11}.         \tag{10}
$$

## 6. Repairing the residual and deciding the threshold

A sharper norm for the Euler terms is useful here. With $D_b(W)$ defined by right multiplication and normalized trace, its adjoint sends $H$ to $(H\otimes I)W/s$. Its squared Hilbert–Schmidt norm is
$$
     \operatorname{Tr}\!\left[H^*H\,\frac{\operatorname{Tr}_5 W^2}{162}\right]
     = (11/12)^4\|H\|_F^2 .
$$
In fact the last-slot normalized trace of $(I-F/2)^2=5I/4-F$ is $11I/12$ at a qutrit, and $F_Q^2=I$ at the qubit. Swapping the two final slots gives the same norm for $D_a(W)$. Restriction to a subspace can only decrease this bound. With the measurement norms in [measured-equations.md, §1](measured-equations.md) this yields
$$
             \|(J\mathcal L)^*\|\le
       \sqrt{(3+2(121/144)^2)1.001^2+1.42^2}<2.6 .
$$
This replaces the coarser 7.6 in the general inverse estimate. The checker euler_norm tests both local traces by integer arithmetic.

By (10), (4) and [measured-equations.md, (3)](measured-equations.md) there is a correction of the measured coefficients of Euclidean norm at most
$$
                      4004\cdot1.25\cdot10^{-11}=5.005\cdot10^{-8}.
$$
Use the signed changes $\Delta F_5,-\Delta g,\Delta h$ on their three corresponding output blocks in (3), and the transpose corrections on the chart tests. Each of these three arbitrary multipliers has change at most $1.001$ times the coefficient bound in Hilbert–Schmidt norm. The three measured chart corrections have norm at most $1.42$ times that bound. They are exactly supported on $P_i$. The remaining chart-zero correction, supported on $P_0$, has norm at most
$$
                   (1+2.6\cdot4004)1.25\cdot10^{-11}=1.301425\cdot10^{-7}.
$$
Thus (9) remains strictly negative on every nonempty complementary subspace, and now the residual is exactly zero.

The two upper tests change in operator norm by at most $(b_0/s)\|\Delta g\|_F$ and $2b_0\|\Delta h\|_F$, since the normalized trace and the qubit swap are contractions in Hilbert–Schmidt norm. Using $b_0<33000$ and $(2+1/s)1.001<3$, their corrected sum is bounded by
$$
             0.781+0.051+3\cdot33000\cdot5.005\cdot10^{-8}=0.83695495<0.84 .
$$
This proves (1) by §2 under the stated checks.

For the Werner state $(I+\alpha F)/(9+3\alpha)$ the partial transpose of the numerator is $I-t|\Omega_3\rangle\langle\Omega_3|$ with $\Omega_3=\sum_{i=1}^3 e_i\otimes e_i$ and $t=-\alpha$. Vectorization gives exactly $q_4(t,C)$, with the matrix rank equal to the Schmidt rank across the parties. The Schmidt-rank-two distillability criterion is used in [Tomar, §2](https://hexagonmath.org/pdf/2611.00464v1#page=3). Equation (1) implies every lower-copy endpoint by tensoring with copies of a traceless matrix unit of norm one. At $0\le t\le1/2$ expand each local factor as $(1-2t)I+2t(I-|\Omega_3\rangle\langle\Omega_3|/2)$. The terms with identities sum lower-copy endpoint forms on blocks of rank at most two and are nonnegative. For $t\le0$ the local factor is positive. Conversely $C=\operatorname{diag}(1,1,0)\otimes |0\rangle\langle1|^{\otimes3}$ gives $2(1-2t)$. Hence the four-copy threshold is exactly $\alpha=-1/2$.

## 7. Consequences of strictness

At any nonzero zero of (1), rank is two since a dyad has strictly positive form by $\prod_j(I-F_j/2)\succeq I/16$. Normalize the frame as in §2. Equations (2) now apply with $\mu=0$. All the signed tests have nonpositive contributions, and their sum vanishes. Strictness of the corrected chart-zero test implies
$$
                             a^{\otimes4}\otimes b\in Z_0 .        \tag{11}
$$
This gives an equality classification without computing equations for every individual vector in $Z_0$.

For distinct physical sites $i,j$ let $\mathsf A_i$ be alternation and $\mathsf S_i$ symmetrization of three replicas at site $i$, as orthogonal projections. On the first three replicas consider
$$
                     \mathsf A_i(I-\mathsf A_j)
                            \prod_{k\ne i,j}\mathsf S_k .
$$
It kills every generator of $Z_0$. For active $i$ its local support has dimension at most two. For spectator $i$ contract the symmetrized sites against cubes of arbitrary linear forms, which span the symmetric dual. If $j$ is active the remaining spectator fiber at $i$ is a single vector repeated three times. If $j$ is a spectator the remaining two-site spectator cube is invariant under simultaneous permutations of $i,j$, so alternation at $i$ forces alternation at $j$. Linearity and (11) thus give $R(\operatorname{ran}C)=0$ in [conditional-planes.md, (1)](conditional-planes.md). By its two-plane criterion the range factors as a plane on local qubits times an arbitrary fixed spectator tensor.

On this range the spectator compression is strictly positive by the dyad bound. At each active site the compressed matrix form is projection off the line $[I_2\ 0]$. As in [zeros-three.md, §4](zeros-three.md), the local polynomial map $D\mapsto z^\top D\binom{Ez}{w}$, where the column is formed by stacking $Ez$ and $w$ and $E=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$, has exactly the same kernel. Use independent variables at every site. If the two range polynomials, after removing their common spectator factor, are $p,r$, they are coprime. The resulting identity $p g_1+r g_2=0$ forces the two column polynomials to be $r l,-p l$, with $l$ supported only on the spectators by the multidegrees. Thus all nonzero zeros have, up to ordering, exactly the form
$$
        C=(s_0 t_0^*)\otimes V(p r^\top-r p^\top)
                          (E^{\otimes |J|})^{-1}V^*.              \tag{12}
$$
Here $J$ is a nonempty set of active sites, $p,r$ are independent qubit tensors, $V$ is a product of qubit embeddings into the active qutrits and $s_0,t_0$ are arbitrary nonzero spectator vectors. Conversely the polynomial identity proves vanishing for every such matrix. Its nonzero singular values agree. This is the qutrit four-site case of the family proposed in [Mishra and Senthilkumar, §8](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md).

Nonnegativity also propagates to any number of qutrit sites if all but at most four admit a local plane supporting the range or co-range, with the side allowed to vary. In fact a compressed two-by-three local factor at $t=1/2$ is separable by the explicit slice decomposition in [adaptive-qubit.md](adaptive-qubit.md). Contracting its product tests and iterating leaves matrices of rank at most two on at most four sites. This implication does not settle five or more unrestricted sites.

## 8. Comparison and verification

[Tomar, Theorems 1.2 and 1.4](https://hexagonmath.org/pdf/2611.00464v1#page=2) give the three-copy threshold and a four-copy qutrit bound through $t=0.4979$. The [Mishra–Senthilkumar four-replica notes](https://github.com/anshM123/werner-npt-research/tree/7d358036d24acc3bf7efa35075dff964cce25067/four-replica-notes) include the Hermitian endpoint. Their methods and the earlier work on moment relaxations motivate the tests here. See [literature.md](literature.md) for the separate question of existence of NPT bound entanglement away from this endpoint. No priority claim is made.

Extract four-endpoint-verification.zip and the six input archives four-measure.zip, four-frames.zip, four-fill-a.zip, four-fill-b.zip, four-signs.zip and four-short.zip into the same clean directory. Retain the subdirectories. Run the following with assertions enabled, in order.

    python -B -u verify_physical5.py
    python -B -u gap_build5.py
    python -B -u verify_signed5.py

The ingredients checked by these commands are respectively the exact kernel lower bound and supports, the quantitative inverse, and the signed equality including its error and repair. The arithmetic assumes direct binary64 dot products rounded to nearest as in the companion notes. Use a 64-bit Python environment with one BLAS thread. The original comparison logs are summarized in [measured-equations.md, §6](measured-equations.md). In sign_full5.log the sign tests pass on all 1,683 sorted tuples with nonzero equal-letter space. The record verify_repair5.log combines the five signed fields. The compressed center norm is below $8.777\cdot10^{-12}$, its accumulated local error below $1.638\cdot10^{-12}$, and the added global long-field error below $1.822\cdot10^{-14}$. Including the short projection allowance and the 1.005 multiplier gives a total below $1.049\cdot10^{-11}$. The initial trial budget of $5\cdot10^{-12}$ was too small for that bound. The local partial traces above permit (10) with the same arrays. A clean compact-input replay is in progress.
