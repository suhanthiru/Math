# Error bounds for the split five-replica replay

28 December 2026. The mathematical tests are those of [five-replica-bound.md](five-replica-bound.md), with the two extra four-slot Gram terms from [two-extra-cuts.md](two-extra-cuts.md). In this replay the offset there is **zero**. The 18 coefficient and frame files in five-sharp are a fresh set. This note specifies the changes to the arithmetic in [replay-five.md](replay-five.md), whose local algebras, exact variable definitions, coverage proof and arithmetic model are retained. No tolerance is used to classify a coefficient as an exact zero.

## Setup

Assume real binary64 elementary operations rounded to nearest, with direct dot products as in the earlier replay. Set $u=2^{-53}$, $\gamma_k=ku/(1-ku)$. A dot of length $w$ admits the bound $\gamma_{w+1}$ times the product of the absolute input vectors. For norms use the guarded Frobenius bound fro and $\beta(A)=\sqrt{\||A|\|_1\||A|\|_\infty}$, computed by beta for sparse real matrices. The latter bounds both the operator norm and the operator norm of the absolute matrix. All NumPy routines used for approximating eigenvalues or Cholesky factors only supply candidates checked separately. These are error estimates for the given code and arithmetic model.

The routine grid in split_dot5.py writes a binary64 array $X=X_h+X_l$. If $m$ is its largest absolute entry, use grid step $2^e$, $e=\max(-500,\operatorname{frexp}(m)_{\rm exponent}-p)$. Round to the nearest grid point. For a zero array the choice of grid is immaterial. Each high part has at most $2^p$ grid units. Subtraction is exact since a nonzero rounded entry lies between one half and twice the original in magnitude, with unchanged sign. Except for an absolute guard from the minimum grid exponent,
$$
             \|X_l\|_F \le \sqrt{\# X}\,2^{-p}\|X\|_F .
$$
If $w2^{p+q}\le2^{53}$, a dot product on high parts with precisions $p,q$ has **exact** products and sums, in every order. Indeed every intermediate result is an integer of absolute value at most $2^{53}$ times a common power of two. The cap on the exponent prevents underflow on these products. All entries passed to grid have magnitude below $10^{12}$. Power-of-two scaling and rounding to integral multiples use binary64.

## Gram tests and compressions

For a sparse left factor $A$ with row width $w$, the routine Dot evaluates
$$
       Y=A_hX_h+(A_hX_l+A_lX).
$$
The first product is exact. The other two products and the parenthesized addition cost in Frobenius norm at most
$$
     \gamma_{w+2}\big[\beta(A_h)\|X_l\|_F+\beta(A_l)\|X\|_F\big].
$$
The last addition costs at most $u/(1-u)$ times the computed result's norm. The corresponding densegram computation for $KK^\top$ uses $\|K_l\|_F(\|K\|_F+\|K_h\|_F)$ in the brackets. There $w$ is the column count, or one if empty.

Every repeated Gram block is checked this way. For $V H V^\top$ the check neariso from precise_cut5.py bounds $\|V\|_2\le1.001$. Thus the Gram input error is amplified by at most $1.001^2$, the first product error by at most $1.001$, the second by one. The products are computed by striping the rows and columns according to the qubit index. Errors at disjoint positions are combined in quadrature.

The average at coincident labels is computed by two bincount sums with p equal to 47, so the high sum of at most 24 elements is exact. In the norm after replication to the original positions, the low-sum error after averaging is at most $\gamma_{25}\|X_l\|_F$, by the contraction of averaging applied to absolute values. Two additional roundings account for addition and division by the count. These operations and the preceding multiplications give the total field error by summing squares with orbit multiplicities. This part uses no accuracy assumption about the supplied outer factors beyond the verified upper bound on their norms.

For a compressed block $T^\top H T$ in precise_comp, let $n,e$ be the operator bound on the exact frame and the error in its computed realization. The input error costs $n^2 e_H$. Changing the frames costs $(2n+e)e\|\widehat H\|_2$, estimated using the smaller of two upper bounds, Frobenius and the geometric mean of the absolute row and column sum maxima. Dot bounds the two products as above, multiplying the first error by $n+e$. The result is symmetrized and scaled as in the earlier replay.

## Crossing with a high and a low part

In split_cross5.py the normalized local crossing matrices are computed from the exact rational intertwiner already verified in path_algebra5.py. For each entry truncate the absolute square root at 96 binary places using integer square root. Take a high part $T_h$ on the grid $2^{-22}$ with at most $2^{22}$ grid units, and a low part $T_l$ obtained by converting the integer remainder to binary64 at scale $2^{-96}$. The checked bound is $|(T_l)_{ij}|\le2^{-22}$. Thus each entry error for their sum as real numbers is at most $2^{-96}+2^{-22}u$. Structural zeros agree with the exact matrix.

Within one batch write the floating pair $H,L$ for the current real sum $D=H+L$, starting at $L=0$. Form $X=\operatorname{fl}(H+L)$, the 25-bit high part $A$ of $X$, and $B=\operatorname{fl}(\operatorname{fl}(H-A)+L)$. On the first step use the exact grid residual. Return the pair
$$
              H'=T_h A,\qquad L'=\operatorname{fl}(T_h B+T_l X).
$$
The first product is exact because $42\cdot2^{47}<2^{53}$. This step describes each of the four physical axes and the last qubit axis after the indicated reshapes. Here are explicit bounds, with absolute guards understood.

* Each batch has fewer than 3,200,000 entries. Thus $\|X-A\|_F\le5.34\cdot10^{-5}\|X\|_F$. Take $\|L\|_F\le7\cdot10^{-5}\|D\|_F$ inductively. Then $\|H-A\|_F\le1.24\cdot10^{-4}\|D\|_F$. It follows that $\|A+B-D\|_F\le0.0002u\|D\|_F$, and $\|B\|_F\le5.35\cdot10^{-5}\|D\|_F$. The use of $X$ in the last product costs at most $42\cdot2^{-22}u\|D\|_F$.
* On these batches a local factor acts by independent orthogonal blocks of order at most 42, with the identity on the other indices. The norm of its absolute value is at most $\sqrt{42}$. For the high part one may use 6.5 and for the low part $42\cdot2^{-22}$. The error of the two low products together and their addition is at most
$$
 \gamma_{44}\big(6.5\cdot5.35\cdot10^{-5}+42\cdot2^{-22}(1+u)\big)\|D\|_F
                       < 0.016u\|D\|_F .
$$
  Using $\|T_h\|_2\le1.000011$ to estimate the size of $L'$ gives $\|L'\|_F<6.5\cdot10^{-5}\|D\|_F$. The local coefficient errors cost at most $42(2^{-96}+2^{-22}u)\|D\|_F$. Together these estimates give a real pair-sum error below $0.02u\|D\|_F$ at one step. Orthogonality then gives the induction bound on $\|L'\|_F$ relative to $\|H'+L'\|_F$.
* After five steps the cost is below $0.101u$ times the input norm. Selection of representatives can amplify this part by at most $\sqrt{24}$, as in replay-five.md. The final addition is bounded on the **selected** outputs themselves by $u$ times their pre-rounding norm, since each is one scalar addition. Hence $2u$ times the computed input norm suffices for the crossing. The Gram error passes unchanged through the exact orthogonal map. At each sorted output label divide the total error by the square root of its orbit size, then apply the ordinary multiplicity scale as before.

## Frame products and the shorter tests

In split_frames5.py each single-axis action uses the same pair recurrence with a 29-bit data grid. The exact generator entries come from the rational diagrams with the path weights, so that the signed square root gives the orthonormal action. Before splitting, compute the designated swap, difference or half-difference on a $2^{-96}$ grid, with truncation error at most $2\cdot 2^{-96}$. There are at most two nonzeros in a row or column. The high part has at most $2^{23}$ units on the $2^{-22}$ grid. The leading dot is exact since $2\cdot2^{23+29}=2^{53}$.

For clarity, even when an exact axis has a small singular value we can bound the pair errors in units of the original input norm times the product of the axis **upper** norms so far. Each upper norm is 1 or $3/2$. Less than $2^{24}$ entries give a residual at most $2^{-17}$ times the computed input norm on the 29-bit grid. With a low part of norm at most $2\cdot10^{-5}$ in these units, the two residual additions cost below $0.00005u$ in the same units. Using 3.1 and $2\cdot2^{-22}$ as bounds on the absolute high and low factors, the two low products and addition cost below $0.00012u$. The coefficient and low-input errors add less than $0.00001u$. The new low part has size below $2\cdot10^{-5}$ in units of the new upper bound, using the spectral norm of the high part at most the exact upper bound plus $10^{-6}$. These estimates allow an accumulated error $0.05u g\|T\|_F$ before adding the final pair, where $g=1$ or $(3/2)^4$. The computed norms at intermediate steps are within a factor 1.001 of the corresponding upper bounds. The final addition is charged separately. For the adjacent-swap residual compute $X-T$ before adding the low term $Y$. The allowance uses $2u\|\operatorname{fl}(X-T)\|_F$ and the inflated Frobenius residual, which also covers the rounding of the final small sum. Exact ranks and the average over the permutation group certify the symmetric frame as in the earlier note.

The lower four-slot tests and the two additional short signs use the existing arithmetic, with the improved frames only when a PreciseFrame is passed. In nested2 the matrix in the middle is a direct sum of parent matrices. The norm bound uses their maximum operator bound. Frame perturbations are bounded as in the preceding section for a rectangular pair. For each nonempty computed summand $X H Y^\top$, the two direct products are bounded separately by the row widths and $\beta$ of the actual submatrices. Propagate the first error by the norm of the computed left frame and charge $u/(1-u)$ times the computed Frobenius norm after each addition. The formulas include small upward guards and a final symmetrization. The top eigenvalue check sharp_upper uses densegram for $RR^\top$ and a candidate shift of $2\cdot10^{-14}$. It bounds the defect by the measured residual plus the Gram allowance and $3u$ times the sum of the two computed norms. Only the increasing shift in the candidate has changed in size. Accuracy of the proposed Cholesky factor is unnecessary.

The norm guards and fail-on-invalid settings are as in replay-five.md. Split intermediate products have no larger bounded dimensions. Absolute guards of $10^{-75}$ to $10^{-55}$ dominate any propagated grid floor term $2^{-500}\sqrt{2^{30}}$, as well as possible subnormal errors. Safety factors at least 1.001 on the new error sums dominate the displayed roundoff corrections, including positive norm bookkeeping over fewer than $2^{32}$ entries. All the final inequalities on $t$ and the coefficient bound use fractions.
