# The paired branch

## What was proved here

For a 43-point kissing code, **at most five unordered pairs can have inner product at most $-1+10^{-10}$**. This quantitative extension uses the same matrices as Nyam-Osor's exact-antipodes result. No priority claim is made. The proof and strict rational comparisons appear in [robust.tex](robust.tex) and [verify_pairs.py](verify_pairs.py). The enlarged-interval conclusions have not been checked in Lean.

For exactly five antipodal pairs, let $P=\{\pm p_i:1\le i\le5\}$ and $U=X\setminus P$, with $|U|=33$. These exact cuts can be added to the typed three-point formulation.

- All distinct $UU$ inner products lie in $(-1+10^{-10},1/2]$.
- At least 33 unordered $UU$ pairs lie in $(-1+10^{-10},-1/2-1/160000)$. The graph on this interval has minimum degree two. [expansion.tex](expansion.tex) gives a family of linear inequalities on triples obtained by weighting this degree condition, plus a neighborhood inequality for the slightly larger graph.
- The sum of $t^2$ over the 40 unordered non-antipodal $PP$ pairs is at least $245/947$. See [orthant.tex](orthant.tex) for the trace and pigeonhole proof. The threshold follows from two exact polynomial identities checked by [check_cuts.py](check_cuts.py).

None of these excludes five pairs in general. The original certificate with sizes $(10,33)$ has $6322\le D+5H_{PP}(-1)<6323$. Its sign is wrong for exclusion. This is a failure of those specific coefficients. The authors' degree-12 and degree-14 estimates for five pairs are numerical and also do not prove a relaxation limit. We did not solve a new high-degree SDP.

## Reproduction

From the project root, use Python 3.10 or newer with NumPy. No solver or network access is needed.

~~~text
python paired/verify_pairs.py
python paired/verify_pairs.py --snap
python paired/verify_pairs.py --extra 1/1000000
python paired/check_cuts.py
python paired/test_verifier.py
python paired/cross_check.py
~~~

The first three runs correspond to [replay.txt](replay.txt), [snap_replay.txt](snap_replay.txt), and [robust_replay.txt](robust_replay.txt). The first script reads only the original JSON from the archive and does not execute third-party source. The last command is an optional, slower check of the most important enlarged intervals. It runs Nyam-Osor's hash-pinned Python checker 2 with only the input read and driver replaced. It uses exact fractions for the original coefficients and full integer Bernstein numerators. It uses the edge order $(xy,xz,yz)$, while our implementation uses $(yz,xz,xy)$.

The regression suite [test_verifier.py](test_verifier.py) rejects invalid matrices, non-strict polynomial signs and unsafe integer ranges. It compares all nine sign polynomials at rational test arguments against a separate exact evaluation of the original certificate. See [controls.txt](controls.txt). These sample checks supplement the proofs on entire boxes. The exploration of a larger uniform increment of $1/200000$ in enlarged.txt was inconclusive on UUU.

## Source data and scope

- [Original preprint and supplement, Zenodo 24194413](https://zenodo.org/records/24194413). Local files are paircap.pdf and paircap_supplement.zip. The archive SHA-256 is 25d55f9047661cb08018a96a76999ddcc83a1db5d34e999ee20c4a99c1a12222. Certificate A inside it has SHA-256 67af11d407c37d4b313a54a0c0342791b4ea62aee8db3d76304667597416d6d0. These match the published fingerprints.
- [Formalization, aiXiv 2611.01607](https://aixiv.online/abs/2611.01607) and [Zenodo 24286088](https://zenodo.org/records/24286088), local file paircap_lean.pdf. Sections 2 and 3 describe the exact theorem and certificate A. The paper reports a checked Lean theorem PC.paircap5R, including kernel positivity through degree 12, with only propext, Classical.choice and Quot.sound. We have not rebuilt that Lean project. The additional 41/42 claims in that paper use a separate assumption Anti40, which is unnecessary for the cuts above.
- The supplemental independent-set arithmetic in check_cuts.py also uses the [classical antipodal cap of 40](https://doi.org/10.1007/s00454-001-0080-5) and the 41/42 restrictions from the formalization. In the graph with exact threshold $t<-1/2$, lifting any independent set $S$ to both signs immediately gives $|S|\le15$. Deleting its external neighborhood and adding $-S$ gives a code of size $43+|S|-|N(S)|$ with at least $5+|S|$ pairs. For $s=|S|\ge1$ this yields $|N(S)|\ge s+1+[s\ge13]+[s\ge14]$. If there are precisely 33 edges, every degree equals two and no cycle is even, since alternating vertices in an even cycle violate strict expansion. The enumerated odd-cycle length profiles are necessary conditions only. This paragraph uses the exact threshold throughout.

## Derivation and trust boundary

For a pole $e$ put $u=e\cdot y$, $v=e\cdot z$, $t=y\cdot z$. The normalized zonal polynomial $P_j^{(n)}(1)=1$ in ambient dimension $n$ gives the two relevant kernels

\[
 P_j^{(5)}(y\cdot z),\qquad
 Q_j(u,v,t)=[(1-u^2)(1-v^2)]^{j/2}
 P_j^{(4)}\big((t-uv)/\sqrt{(1-u^2)(1-v^2)}\big).
\]

Here $Q_j$ is interpreted by polynomial extension at a vanishing denominator. **Positivity justification.** On the unit sphere, sum $h_a(x)h_a(y)$ over any orthonormal real basis of restrictions of degree-$j$ harmonic homogeneous polynomials for the rotation-invariant probability measure. This Gram kernel is invariant under simultaneous orthogonal transformations, since transforming the basis preserves orthonormality. For fixed $y$, the homogeneous lift in $x$ is invariant under the stabilizer of $y$. It is a linear combination of $(x\cdot y)^{j-2r}\|x\|^{2r}$ for unit $y$, by rotational invariance in the perpendicular coordinates. Setting its Laplacian to zero forces the coefficients to obey

\[
 c_r=-c_{r-1}\frac{(j-2r+2)(j-2r+1)}{2r(n+2j-2r-2)}.
\]

The basis sum on the diagonal is the positive dimension of the space by integrating the constant diagonal. The space is nonzero, for example by the real part of $(x_1+i x_2)^j$. Normalizing that sum gives exactly the polynomial generated by the recurrence, independently checked against the normalized Gegenbauer recurrence in the code for $n=4,5$ through degree 12. Thus $P_j^{(5)}$ is PSD. Applying the $n=4$ kernel to the projections on $e^\perp$ with lengths raised to power $j$ on both sides gives $Q_j$, including zero lengths by continuity. Diagonals are at most one, hence absolute kernel entries are at most one. This reasoning uses no four-point kernels.

Index each $Q_j$ feature by type $P$ or $U$ and multiply it by $u^i$ for $0\le i\le12-j$. Summing the feature vectors within type and taking their Gram matrix, then summing over poles of each fixed type, gives the typed PSD blocks. The two-point PSD blocks similarly use sums of $P_j^{(5)}$ features within each type. Only the $UU$ entry is needed in odd degrees. Pair each block with the supplied PSD multiplier. Add the free constant matrices $F_0,G_P,G_U$ inside the ordered sums, subtracting their exact totals outside. With $n=(12,31)$, $f$ the resulting two-point summand and $K$ the ordered triple summand, this gives

\[
 0\le D+\sum_{\{y,z\}}H(y\cdot z)+\sum_{\{x,y,z\}}\Phi,\quad
 D=\sum_a n_a(f_{aa}(1)+K_{aaa}(1,1,1)-n^T G_a n)-n^TF_0n.
\]

Each $H$ includes both pair orders and the six assignments of a triple onto precisely those two points. Each $\Phi$ includes all six orders. All unordered objects here have distinct elements. Six marked antipodes contribute $6H_{PP}(-1)$, and all other pair and triple terms are strictly negative. Triples containing a marked pair have a one-variable slice. Every other triple is covered by a three-dimensional box intersected with the nonnegative Gram determinant. The check gives $-0.373200<D+6H_{PP}(-1)<-0.373199$ on all three runs.

## Independent verifier details

1. For each symmetric multiplier $A$ of size $n$, prove $B=\lfloor10^{22}A\rfloor-nI$ positive definite using fraction-free leading minors. The difference $10^{22}A-B$ is symmetric diagonally dominant with nonnegative diagonal, hence PSD. Check the six odd coefficients directly.
2. Evaluate the count on original rationals. Assemble pair and triple polynomials separately after rounding input coefficients down to multiples of $10^{-22}$. Absolute error per ordered $K$ is at most $(1+\sum_{j=1}^{13}j^2)10^{-22}=820\cdot10^{-22}$ on feasible triples, by the kernel bound above. Each $f$ costs at most $13\cdot10^{-22}$. Deduct $5000\cdot10^{-22}$ from every negated rounded sign polynomial, covering both $6\cdot820$ and $6\cdot820+2\cdot13$. This correction is pointwise on feasible points and does not require any outside-domain kernel bound.
3. Convert to Bernstein form on each rational box. The degree-$n$ coefficients for $x^j$ on $[a,b]$ are the coefficients of $(a+bz)^j(1+z)^{n-j}$ divided by $\binom{n}{i}$ at index $i$. Apply the transform in each coordinate with Python integers. Round down after scaling by $2^{32}$, and do the same for the negative determinant. The explicit magnitude test $<2^{61}$ ensures midpoint sums cannot overflow signed 64-bit integers. Floor averages preserve lower bounds under de Casteljau subdivision.
4. Close a box when the lower coefficients of the corrected polynomial are all positive, the negative determinant is strictly positive, or a nonnegative rational multiple of the negative determinant added to the corrected polynomial makes all lower coefficients strictly positive. The latter works because on a feasible point the added term is nonpositive. The multiplier test uses unbounded integers. Every other box is split in two. Any inconclusive result raises an exception. The recorded tree counts are diagnostics and have no role in acceptance.
