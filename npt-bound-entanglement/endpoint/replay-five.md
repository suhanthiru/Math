# Verification of the fifth-order matrix inequalities

This accompanies [five-replica-bound.md](five-replica-bound.md).
All matrices in the certificate are defined by the data and operations
below over the reals. In particular the columns of every Gram factor
are the exact dyadic numbers stored in the archive. There is no assumption
that a numerical optimizer has returned a feasible point.

## Repeating the check

In the repository endpoint folder, keep the directory five-certificate next to the
scripts, and run with assertions enabled. A 64-bit build and about 6 GB
of available memory are recommended. The heavy calculation runs entirely
in memory. For example, in PowerShell the following sets one BLAS thread.

    $env:OPENBLAS_NUM_THREADS = '1'
    $env:MKL_NUM_THREADS = '1'
    python -B verify_graded.py
    python -B verify_lift5.py

The local run used Python 3.12.10, NumPy 2.5.4, SciPy 1.18.1 and
python-flint 0.9.0. The logs are included. The graded check uses integers.
The five-replica check assumes ordinary correctly rounded real binary64
arithmetic with round to nearest, standard dot products, no reduced
precision mode and no fast matrix multiplication based on linear
combinations of submatrices. The dot-product bounds allow reassociation
and fused multiply-add. Neither the eigenvalue solver nor Cholesky
factorization needs a specified numerical accuracy. Their results are
only proposals for residual checks. This is a computer-assisted proof
under the stated arithmetic model. There is no formal proof-assistant
verification.

## Representation of tests

At one site of dimension $m\in\{2,3\}$, use $r$ slots, with
the last $c$ transposed. Write $D_\pi=(U_\pi)^\Gamma$ for permutation
diagrams whose output wire $j$ comes from input $\pi(j)$.
Using the inverse indexing throughout would give the same algebra.
The local matrices in [path_algebra5.py](path_algebra5.py) act on
multiplicity spaces indexed by terminal labels $\lambda$.
Write $d_\lambda$ for the positive integer called dim in that script.
A block acts as itself repeated $d_\lambda$ times.

Here is why the proposed chart is valid.

1. To multiply diagrams identify the intermediate wires, reversing an
   external input-output pair at each transposed site of the diagram.
   Each free loop contributes $m$. The code enumerates all diagrams
   by multiplication by adjacent generators and verifies every such
   multiplication, including those that revisit a diagram. This proves
   the product table by induction. The adjoint sends $\pi$ to its
   inverse. The trace is $m^{\#\mathrm{cycles}(\pi)}$.
2. In rational path coordinates write $R_\pi$ for the proposed block
   matrices. Their orthonormal entries are
   $(R_\pi)_{ij}\sqrt{w_i/w_j}$ for positive integers $w_i$.
   The multiplication checks are rational. Adjoint and trace are
   checked with these weights and the stated multiplicities. Trace
   of the adjoint times any linear combination now proves that the
   kernels of the diagram and proposed representations coincide.
   The matrix with diagram columns has full row rank over the rationals.
   Thus **arbitrary** matrices on the listed blocks are available.
   A trace-preserving star isomorphism with this full direct sum gives
   the claimed multiplicities, for example by taking ranks of the
   diagonal matrix units. In particular positivity is blockwise.
3. For $c=0$, the routine prefix checks all diagrams fixing the final
   slot. Entries between distinct parent labels vanish, and within a
   parent the signed squares of orthonormal entries agree exactly with
   those for $r-1$. Thus tensoring an ordinary operator with an
   identity means placing a copy on each listed parent subblock.
4. Normalize matrix entries by $\sqrt{d_\lambda}$ for Hilbert–Schmidt
   coordinates. The change taking $D_\pi$ to $U_\pi$ is the actual
   partial transpose. In rational coordinates it is computed from
   $T M_c=M_0$ on all diagram columns, with full row rank already
   verified. The exact identity $T^\top\operatorname{diag}(s_0)T
   =\operatorname{diag}(s_c)$, $s_{ij}=d_\lambda w_i/w_j$, checks
   orthogonality in the normalized coordinates. The signs and squares of
   the resulting entries are rational. The routine rad truncates a
   square root on the $2^{-64}$ grid using an integer square root
   before conversion to binary64. For an entry of magnitude at most
   one the absolute error is at most $2^{-53}$. Nonzero crossing
   entries are checked to remain nonzero.

Tensor the four qutrit algebras and the qubit algebra. For a tuple $L$
of terminal labels put $d(L)=\prod_\lambda d_\lambda$, with
multiplicity in this product. The four physical labels are stored in
sorted order. Use $o(L)$ for the number of distinct site permutations.
Average each supplied matrix over the stabilizer of its four physical
labels and extend by permutations to the other placements. This is
part of the definition of the tests. It makes it sufficient to check
each sorted $L$. The resulting operator inequalities, blockwise on
the full Hilbert space after restriction to symmetric slots, apply to
every input. There is no assumption of symmetry between physical sites
of the given input.

### Multiplier files

* In L0 through L3, D0 through D3 and v1 through v4, each stored
  label has an arbitrary sparse matrix $U$ and a block diagonal
  $H$ made by repeating blocks $-K K^\top$ the specified number
  of times. Use $U H U^\top$ in **normalized** coordinates and zero
  for absent labels. The ordinary block before averaging is
  $U H U^\top/\sqrt{d(L)}$. No orthogonality of $U$ is needed.
  After the site average a negative operator is obtained in the cut
  chart. Apply the crossing on all five local factors, then undo the
  permutation of complete slots from the table in the note.
* The file extra contains $b_0,\eta$, the cap and ordinary matrices
  for $g,h,j,k,F_4,F_5$. The file wide contains the extra four-slot
  gauge matrix and $\eta_{\rm wide}$. All unspecified blocks are zero.
  The code checks the scalar signs. Interpret the cap as the exact
  rational $0.002096256$.
* Frame files are proposals for verifying the symmetric-slot
  restriction. They have no role in defining the multipliers.

At order five there are 103 local normalized coordinates at a physical
site and 42 at the qubit. A symmetric field has
$\binom{106}{4}\,42=208642980$ real entries. In
[gram_field5.py](gram_field5.py) and [poly_cross5.py](poly_cross5.py)
the physical coordinates include both matrix indices. A sorted
four-tuple $i_1,\ldots,i_4$ of zero-based coordinates has index
$\sum_{j=1}^4\binom{i_j+j-1}{j}$. An entry stores the value at
one ordered tuple. Consequently a stabilizer average is computed by
summing coincident entries and dividing by their frequency, at most
24. For the crossing, group by the four connected components of the
local transformation containing the input positions. With the
components in sorted order, expand the axes within the components,
apply each local matrix in turn, then select one representative when
components coincide. The qubit is transformed without sorting. The
count is checked and every output location must be finite after
initialization by NaNs. The separate poly_cross5.py test compares this
implementation with an uncompressed tensor contraction at lower orders.

### Restricted and nested tests

The first $r-1$ complete slots are symmetric. At each terminal tuple
the orthogonal projector $P$ is the average of simultaneous
permutations of these slots. Compute its rank exactly by averaging the
products of local characters. The frame file must have precisely that
many columns at each tuple, including zero for omitted tuples.
For a supplied frame $T$ the intended basis is $PT$.
The two total dimensions, with multiplicities and site orbits, are
116925768 and 4823187930. These also equal
$162\binom{162+r-2}{r-1}$ at $r=4,5$.

[extra5.py](extra5.py) implements parent embedding. For a gauge matrix
on $r-1$ physical replicas and $r$ qubits, subtract the partial
qubit trace tensored with $I_2/2$. On each qubit parent $\beta$
this subtracts the sum of the diagonal child subblocks at $\lambda$
times $d_\lambda/(2d_\beta)$. This follows by pairing with arbitrary
parent matrix units and using the trace weights. Then insert identities
on the missing physical sites. To test $G^*$ sandwich between
frames acted on by $S$ on both sides and divide by 9.

For $D_a(W)^*J$ sandwich $J\otimes I$ between $S$ on the left
frame and $SW$ on the right frame and divide by $\sqrt{162}$.
For $C_a^*$ use $S$ on both. For $D_b(M)^*J$ use the unchanged
left frame and $M$ on the right. These formulas fix the orientation
of nonsymmetric matrix entries. The function nested sums over disjoint
parent blocks, reordering every parent to its sorted tuple. The full
four-slot $L$ of (3) is built before insertion into the five-slot
test. Tests on $Y$ alone can use the smaller symmetric compression.

## Error bounds

Here $u=2^{-53}$, $\gamma_n=nu/(1-nu)$. For a real dot product
of length at most $w$, expanding the rounding factors on each
summand bounds the absolute error by $\gamma_{w+1}$ times the dot
product of the absolute values. The same bound holds with fused
multiply-add. In particular, for a sparse real matrix $U$ of row
width $w$, left multiplication of $M$ costs at most
$$
 2(w+2)u\,\beta(U)\|M\|_F,\qquad
 \beta(U)=\sqrt{\|\,|U|\,\|_1\|\,|U|\,\|_\infty}
$$
in Frobenius norm. This follows by taking the entrywise bound and
using the two-norm bound on $|U|$. A right product uses the
corresponding transpose. No condition number of an inverse enters
these estimates.

All subsequent bounds use the Frobenius norm for field and frame
errors. On the ordinary coefficient matrices a stored error bounds
the operator norm. Direct sums of those errors use the maximum.
A restriction, a group average and taking the Hermitian part are
contractions in their respective norms.

### Gram assembly and the crossing

For a block let $\widehat H$ be the computed repeated negative
Gram matrix, $w$ the row width of its sparse outer factor $U$,
$m$ the largest Gram column count and
$p_H^2=\sum_j b_j\|K_j\|_F^4$, with $b_j$ the repeat count.
Use $l=\operatorname{bitlength}(\max(m,1))$.
The Gram dot products are split until each leaf has at most 12
entries. Adding along the binary tree gives a Frobenius error at most
$\gamma_{14+l}p_H$ by the bound
$\||K||K|^\top\|_F\le\|K\|_F^2$.
The two multiplications by $U,U^\top$ contribute at most
$((1+\gamma_{w+1})^2-1)\beta(U)^2\|\widehat H\|_F$.
The code works by qubit columns, which partitions the same matrix
products. The stabilizer averages introduce at most
$\gamma_{26}(1+\gamma_{w+1})^2\beta(U)^2\|\widehat H\|_F$.
Indeed replacing each entry by its absolute value preserves the
Frobenius norm before averaging. Thus a sufficient whole-field error
is $2.5u$ times
$$
 k=\left(\sum_L o(L)\,\beta(U_L)^4
 \left[(2w_L+32)\|\widehat H_L\|_F+
                    (16+l_L)p_{H_L}\right]^2\right)^{1/2}.
$$
This includes ample slack for evaluating the positive sums. The
script prints $k$ as round cost.

On each component of size $m$ an exact crossing is orthogonal.
The entry error of the rounded matrix is at most $u$, so its
spectral error is at most $mu$. The norm of its entrywise absolute
value is at most $\sqrt m+mu$. Including dot products gives a
relative Frobenius error bounded by
$mu+\gamma_{m+1}(\sqrt m+mu)$ for each axis. Sizes are checked
to be at most 13 on the four physical axes and 42 on the qubit.
The product of the five one-plus-error factors minus one is less
than $650u$. Selection of one representative among repeated
physical component orders can increase an error norm by at most
$\sqrt{24}$ when re-expanded. To see this, carry each sorted
component list with weight equal to the number of distinct orders
of the components. Within that list equal components have at most
24 index permutations. The corresponding exact results coincide.
The cost $5000u$ times the computed input field norm therefore
suffices. The preceding error in the input goes through the exact
orthogonal map and is added separately. For a fixed sorted terminal
tuple the normalized block error is at most the total field error
divided by $\sqrt{o(L)}$. Multiplying ordinary entries by
$1/\sqrt{d(L)}$ is accounted for separately.

### Frames and contractions

The generator at each factor has at most two nonzero entries in a
row or column, checked by its path construction. Only ordinary
generators are used for the frame operations. For a swap, $I-F/2$
or $F-I/2$, each stored entry has error at most $4u$ including
the arithmetic. The exact operator norm is bounded by 1 for a swap
and $3/2$ for either physical difference. The spectral error of
the stored axis matrix is at most $8u$, and its entrywise absolute
value has norm at most 4. Together with a width-two product this
costs less than $22u$ times the input Frobenius norm per factor.
Successive action on at most five factors costs at most
$140u\,g\|T\|_F$ for input $T$, where $g=1$ or $(3/2)^4$
as appropriate. Any earlier frame error is multiplied by $g$.

For the supplied $T$, bound $\|T^\top T-I\|_2$ by the computed
Frobenius residual plus $3(w+2)u\|T\|_F^2$, using the row width
of $T^\top$. To control $T-PT$, bound $\|(I-S_i)T\|_F$
for each adjacent transposition among the first $r-1$ letters.
The average of permutation differences is bounded by the largest
such residual times $\binom{r-1}{2}$, by telescoping and unitarity.
Call this bound $\delta$. Since $P$ is an orthogonal projector,
$$
 \|T^\top PT-I\|_2\le \|T^\top T-I\|_2+\delta^2<10^{-7}.
$$
The last inequality is checked separately on every block. Together
with the exact ranks this proves coverage and permits dividing a
positive upper bound on the compressed matrix by $1-10^{-7}$.

In [bound5.py](bound5.py) a Frame has computed matrix $A$,
Frobenius error $e_A$ and two-norm bound $n_A$ on its exact value.
For $A^\top M B$ put
$x=2(w_{A^\top}+2)u\beta(A^\top)$ and define $y$ with $B$.
Applying the earlier dot product estimate first with $B$ and then
with $A$ gives the bound used in nesterr,
$$
 \big[(x+e_A)n_B+(n_A+e_A+x)(y+e_B)\big]\|\widehat M\|_F
          +n_A n_B e_M .
$$
Here $e_M$ bounds operator error. For nested computations, take
$M$ block diagonal over the parents in the embedding, counting
repeated blocks. The error of adding $n$ separately computed
summands is bounded by
$3u(n+1)\sqrt{n+1}\, n_A n_B\|\widehat M\|_F$.
This uses Cauchy–Schwarz on the list of block norms and the bound on
each submatrix product. The small rounding and frame perturbations
are covered by the factor 3. Multiplication of two frames only,
as in simple_comp, uses the single-product bound.

The bare multiplier matrices are averaged over at most 24
permutations, incurring at most $40u$ times their supplied norm.
For the gauge the child weights are nonnegative and sum to one at
each parent, from $\sum_{\lambda\to\beta}d_\lambda=2d_\beta$.
There are at most two qubit parents and at most two children per
parent. The stabilizer average, weighting, addition and subtraction
therefore fit within $400u$ times the sum of the supplied norms
at the same four physical labels. The ordinary scalar factors have
relative error at most $4u$ including the conversion of the rational
cap, division and square roots. The function scale uses $7u$ for
this and the product. Sums and Hermitian parts have their own
rounding allowances.

### Numerical guard margins and signs

Norm bookkeeping uses sums of nonnegative squares or absolute
values. Norms in fro are inflated by $1.0001$ after fewer than
$2^{30}$ entries, where $\gamma_{2^{30}+3}<1.2\cdot10^{-7}$.
The same inflation in beta covers the much shorter sparse sums.
The positive expression for $k$ and the measured field norm use
fewer than $2^{32}$ scalar entries in these data, with
$\gamma_{2^{32}+10}<5\cdot10^{-7}$. The constants 2.5 and 5000
above exceed what is needed even after a $10^{-4}$ relative
enlargement. Error recurrences in the script include local upward
allowances of at least $1.00001$ where the displayed conservative
constants do not already suffice. They involve fewer than 10000
positive operations on any path after the norm estimates. The
absolute guards in the scripts cover subnormal arithmetic. For
example even using $2^{-1022}$ per tiny binary64 result and
$2^{40}$ such results per norm estimate gives a square-root
error below $10^{-147}$. The frame and coefficient bounds add
guards of $10^{-80}$ to $10^{-55}$. The operations here have
bounded depth, with the largest scalar amplification in (3) below
$10^8$. Invalid values and overflows fail the check.

Finally, for a computed symmetric matrix $Y$ with operator error
$e$, propose $c$ slightly larger than its estimated largest
eigenvalue. Compute $M=cI-Y$ and take any candidate $R$ for a
Cholesky factor. With $\widehat H=\operatorname{fl}(RR^\top)$,
dimension $n\le399$, the routine upper bounds the top eigenvalue by
$c+e$ plus the defect allowance
$$
 \|\operatorname{fl}(M-\widehat H)\|_F+
 4u(\|M\|_F+\|\widehat H\|_F)+2(n+2)u\|R\|_F^2 .
$$
The code adds a further relative guard and a rounding allowance
for the final addition. This works because the exact $RR^\top$
is positive semidefinite. No lower bound on a small pivot is needed.
Testing $-B_5$ gives the required lower bound on $B_5$.


## Recorded bounds

The run in verify_lift5.log checked the 16-file manifest. The log
includes the output up to and including the rational margin. The
original final timing line was omitted because the timer variable
was reused for the rational endpoint. The code now uses a separate
name for the endpoint. The last cut completed in about 260 seconds
from the start of verification. The numerical checks are unchanged.

| Test | Sorted blocks | Upper bound before metric correction, rounded up | Bound used |
|---|---:|---:|---:|
| $A_{\rm wide}$ | 102 | 0.780000001 | 0.79 |
| $A_{\rm small}$ | 102 | 0.035509543 | 0.036 |
| $H$ | 204 | 0.050120558 | 0.051 |
| $-B_5$ | 204 | $6.908801\cdot10^{-7}$ | $6.92\cdot10^{-7}$ |

The largest pointwise error allowance need not occur on the worst
block. For the last test, the block with largest verified upper
bound has physical labels $(3,1,1)$ three times and $(3,2,0)$
once, with qubit label $(3,2)$. Its compressed order is 224.
The candidate upper bound is about $6.8610\cdot10^{-7}$.
The assembly error is at most $4.780\cdot10^{-9}$ there and the
Gram defect below $3.31\cdot10^{-12}$.

