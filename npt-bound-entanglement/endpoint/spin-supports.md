# Exact spin supports in all five transpose charts

28 December 2026. An exact dimension and coordinate calculation for the unrestricted four-copy qutrit Werner endpoint. The five slots are auxiliary replicas of two-column factors. The calculation does not assume that an unknown witness is supported on local qubits.

## 1. Result

Let $K=(\mathbb C^3)^{\otimes4}\otimes Q$, $Q=\mathbb C^2$. Consider the five charts obtained from $a^4b$ by permuting whole slots and conjugating some of them. Upper case denotes conjugation. In a chart take the subspace fixed by permutations of equal letters. Write $R$ for that subspace and $Z$ for the span in it of the spin kets defined below. Include independent unitary changes of local basis, acting in the conjugate representation on capital letters. Write $U=R\ominus Z$. These are spaces of kets.

For any of $R,Z,U$, let $s(\cdot)$ be the real dimension of its space of invariant real symmetric operators after averaging over the four physical site permutations as well as the local unitary groups. In particular a two-sided Gram test supported off the spin kets has $s(U)$ free real entries before imposing sign. The exact dimensions are
$$
\begin{array}{c|r|r|r|r}
\text{chart}&s(R)&s(U)&s(R)-s(U)&s(Z)\\\hline
 aaaa b &186771&159207&27564&7887\\
 aaaa B &186771&118279&68492&17658\\
 aaa b A &2921776&1427873&1493903&438656\\
 aaa B A &2921776&562788&2358988&1094324\\
 aa b AA &6555974&962477&5593497&2935696
\end{array}                                                       \tag{1}
$$
The third numerical column also includes the mixed blocks between $Z$ and $U$. In particular the first Gram equation $P_U Y P_U=0$ leaves 27,564 coordinates. Applying [the derivative theorem](spectator-derivatives.md), the remaining four Gram equations together with the gauge and the two Euler equations have **joint rank at most 25,238** on these coordinates. A lower bound on that rank and control of the inverse on the range are separate issues. No endpoint positivity conclusion follows from this count alone.

The calculation constructs rational equations for all the supports in (1). It uses no spectral cutoff, numerical optimizer or Haar samples.

## 2. The spin kets on active sites

Choose any nonempty set of $k$ physical sites, choose a qubit plane at each, and include $Q$ in the active tensor $H=(\mathbb C^2)^{\otimes k}\otimes Q$. Use the standard embeddings first. The remaining sites are unrestricted qutrits. Put
$$
 E=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad J=E^{\otimes(k+1)},\qquad
 a=x\otimes s,\qquad b=J\bar x\otimes t .
$$
Here the two columns of $x$ have equal positive norm and are orthogonal, and $s,t$ are arbitrary tensors on the remaining sites. Normalization is immaterial for spans. Restore the original order of physical factors. These are the spin-zero pairs of [spin-derivatives.md](spin-derivatives.md) and [spectator-derivatives.md](spectator-derivatives.md).

On every capital slot rotate all active qubits by $E$. This identifies conjugated qubit action with ordinary $SU(2)$ action. Local phases do not change subspaces. The resulting active kets, up to sign, are
$$
                   x^{\otimes p}\otimes (J\bar x)^{\otimes(5-p)},
                     \qquad p=4,5,3,4,2
$$
in the order of (1). Their span on the active systems has the following description.

* For $k=1$ it is the fully symmetric power. A two-by-two frame is proportional to a unitary, so $J\bar x$ is proportional to $x$. Holomorphic polynomials vanishing on all unitary matrices vanish identically. For example a real basis of the skew-Hermitian matrices is a complex basis of all matrices, and the exponential in these local coordinates gives the analytic continuation near identity.
* For $k\ge2$ use the subspace symmetric in the first $p$ slots and separately in the other slots. When $p<5$ impose the single extra kernel condition
$$
               \left[\bigotimes_{\text{active physical }j}(I-F_j)
                     \otimes(I+F_Q)\right]u=0,                      \tag{2}
$$
  with swaps on slots $p-1,p$ numbered from zero.

For the second assertion let $y$ replace $\bar x$. In each physical pair, $I-F_j$ is twice the projector onto the alternating line. Contracting these lines on $x\otimes Jy$ leaves, up to scalar and transpose conventions, $x^T y E^T$ on the two $Q$'s. Its symmetric part vanishes exactly when $y^T x$ is scalar. Thus (2) gives the three quadratic gauge equations. Separate symmetry of the two letter groups allows the displayed pair to be used for any cross pair.

For completeness these equations give the entire span. With $D=2^k\ge4$, the three equations defining $y^T x$ scalar in the two $D$-by-2 matrices are a reduced complete intersection. Over rank-two $x$ they give a smooth irreducible bundle of codimension three. At rank-one $x$ the scalar is zero and two conditions on $y$ remain, for ambient codimension $D+1>3$. Rank-zero $x$ gives codimension $2D$. No other component is possible by the height bound. Height three gives a complete intersection, without embedded components, and generic smoothness gives reducedness. The real form $y=\bar x$ is dense for polynomial identities by the smooth point and real analytic argument in §3 of the companion derivative proof. In bidegree $(p,5-p)$ every vanishing polynomial is therefore a sum of those three equations times coefficients of degree $(p-1,4-p)$, with the ideal part zero when $p=5$. Taking annihilators of the polarized polynomials gives exactly (2) within the separate symmetric powers.

On the spectator sites $s,t,\bar s,\bar t$ can be polarized independently. Their span is the full subspace fixed by simultaneous permutations of equal letters of the chart on those sites. The active and spectator parameters vary independently, hence one takes the tensor product of their spans.

## 3. Embedding the active qubits

For local dimension $d$ and $c$ capital slots let $D_\pi^{d,c}=(U_\pi)^{\Gamma_c}$ denote the local slot permutation with the last $c$ factors transposed. Use the convention that output position $j$ gets input $\pi(j)$. By Schur–Weyl duality and partial transpose these diagrams span the full commutant of the local action. The routine Local in path_algebra5.py checks their rational block models, as explained in [replay-five.md](replay-five.md). In particular multiplication, adjoint, trace and full row rank of the diagram columns are checked exactly. Equality of traces of $M^*M$ gives equality of the kernels of the abstract and concrete diagram representations. The real matrix models can be used for real symmetric operators since all diagrams have real entries and their real span is the full real commutant. In a rational block with positive diagonal path metric $W$, the ordinary orthonormal matrix is $W^{1/2} M W^{-1/2}$.

Compress one site to the qubit plane (use the identity for $Q$) and apply the rotations of §2. Compression simply changes $d$ to two on the diagrams. Rotated partial transpose on a qubit slot $h$ is the map $M\mapsto I_h\otimes\operatorname{Tr}_h M-M$, with the identity reinserted in the same position. At the word level this leaves $U_\pi$ fixed if $\pi(h)=h$, and otherwise gives
$$
                     U_{(\pi(h),h)\circ\pi}-U_\pi.
$$
Applying this rule for the last $c$ slots gives the columns in the ordinary qubit algebra. Denote the source diagram column matrix by $A$, the rotated target columns by $H$. The code computes $T=HA^T(AA^T)^{-1}$ and checks $TA=H$.

For each source label $L$ and target label $l$, with path metrics $W=\operatorname{diag}(w)$ and $V=\operatorname{diag}(v)$, the resulting block map is zero or has the form
$$
           T_{lL}(M)= f V^{-1} B^T W M B,
                 \qquad f>0,\quad B\ \text{integral}.               \tag{3}
$$
This is checked separately for all labels. In fact the matrix with rows $(i,a)$, columns $(j,b)$ and entries $v_a (T_{lL})_{ab,ij}/w_i$ is checked to be zero or rank-one positive using a diagonal pivot and every cross product. Dividing out a common scalar gives $B$ and $f$. For qutrit sites there are 3, 7 and 10 nonzero blocks for $c=0,1,2$ respectively. For $Q$ there are three in each case. The sum is also checked to preserve identity.

It follows that at a fixed source label tuple the spin support is generated by applying the tensor products of the $B$'s to the active columns of §2, retaining the spectator columns unchanged. Take the span over all target tuples, and then over all placements and sizes of the active set. One way to see why this gives the support exactly is to test an arbitrary positive invariant operator on just this source block. By (3) the compressed expectation on the planar inputs is a sum of nonnegative terms. The active and spectator spans in §2 are invariant under the corresponding local groups, so in each target block they contain the full local representation factor times the indicated multiplicity subspace. Vanishing on all the spin kets is equivalent to killing every one of the constructed columns. Conversely a positive operator supported on their orthogonal complement kills the full locally rotated family. This characterizes the support projector. The factors $f$ need not be retained for spans.

## 4. Rational coordinates and exact ranks

The script spin_basis5.py forms the separate symmetric powers by averaging the local permutation products preserving the letters. The projector rank is its character trace. A sampled set of projector columns is retained only after modular independence reaches the full trace rank. Equation (2) is imposed by tensoring row bases of its local factors followed by an integer nullspace calculation. The code basis_tidy5.py takes rational echelon forms in connected components and removes common column factors to keep entries small. The resulting integer arrays use the rational path coordinates of §3.

At a chart tuple the equal-letter projection can be split into small parts. For each local label use the connected components of the union of the permutation matrix supports for its equal-letter group. On each product of components let $P$ be the integer multiple of the group average. Select a principal set $I$ of the trace rank and use
$$
                    P[:,I]P[I,I]^{-1}
$$
as the extension from the selected coordinates. Invertibility is checked over the rationals. These components together provide a sparse extension $E_0\operatorname{diag}(a)^{-1}$ with integer $E_0$, positive integer $a$, and identity rows at the selected coordinates. This extension describes $R$. Only the selected rows are needed to compute the rank of the spin columns, since all of them already belong to $R$.

Let $A$ now denote these integer spin columns in the selected coordinates. The script rank_spin5.py takes the echelon form of $A^T$ modulo $2^{61}-1$, with pivot coordinate set $P_0$ and remaining set $Q_0$. Rational reconstruction proposes an integer matrix $C$ and positive integers $d$. The check is the exact identity
$$
          C A[P_0,:]=\operatorname{diag}(d)\, A[Q_0,:].             \tag{4}
$$
The modular pivots prove the lower rank bound, and (4) proves the matching upper bound. In particular a basis of the spin columns has rows $I$ on $P_0$ and $\operatorname{diag}(d)^{-1}C$ on $Q_0$, with the chart extension above understood. Orthogonal coordinates additionally scale raw path rows by the square roots of the path weights. In the largest column example for $aa b AA$ with physical labels $(2,0,-1)^4$ and $Q$ label $(1,0)$, the matrix has 1,624 rows, 6,488 columns and rank 1,516.

The following sums use one representative of each sorted physical label tuple and each $Q$ label. Here the columns count multiplicity coordinates of kets, before decomposing by permutations of identical physical labels. No unitary representation dimensions are included.
$$
\begin{array}{c|r|r|r}
 \text{chart}&\text{nonempty tuples}&\text{rows of }R&\text{rows of }Z\\\hline
 aaaa b&204&10544&1725\\
 aaaa B&361&11040&3212\\
 aaa b A&376&44064&16980\\
 aaa B A&370&42684&27280\\
 aa b AA&372&63993&44594
\end{array}
$$

## 5. Site averaging and replay

At a sorted tuple let $G$ be its site stabilizer. It permutes the four physical path axes carrying equal labels. For a subspace with a basis in pivot form, the trace of $g\in G$ is obtained by permuting the rows of that basis and summing the diagonal on the pivot rows. The code uses the rational entries of the extension and (4), so it never needs to orthogonalize the basis. Compute $\chi_R,\chi_Z$ in this way and set $\chi_U=\chi_R-\chi_Z$. For each of the three spaces the required dimension contribution is
$$
             \frac1{2|G|}\sum_{g\in G}
                   \left(\chi(g)^2+\chi(g^2)\right).
$$
This is the character average on the symmetric square. The real representation is orthogonal in the path metric. A site-invariant operator is determined by one stabilizer-invariant operator per sorted tuple. Summing the contributions gives (1).

Run with assertions enabled from a clean directory containing the verification scripts.

    python -B -u verify_spin_support5.py

The local replay uses Python 3.12, NumPy 2.5.4, SciPy 1.18.1 and python-flint 0.9.0. The files in work/plane are generated by the check. The exact ranks and characters do not depend on external search data. The final subtraction of 2,326 invokes the separate derivative proof. Run verify_jets5.py for that part.

The dense and sparse contractions on integer arrays use signed 64-bit arithmetic. The local group sums are checked against products of the largest absolute local entries times the group order and an additional dimension factor for traces. The gauge products and plane maps are bounded by absolute row sums times the largest input magnitude. Spectator Kronecker products have one product per entry. For (4) the code checks the largest absolute integer coefficient times the largest absolute column sum and switches to arbitrary integers for large products. Site traces use arbitrary rational sums after checking the individual integer products. All rank decisions are by FLINT over the integers or checked primes. The floating-point versions of local generators available in path_algebra5.py are not used to decide an equality, a dimension or an inclusion in this proof.
