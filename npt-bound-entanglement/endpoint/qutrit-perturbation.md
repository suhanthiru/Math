# Moving two blocks in a qutrit Werner certificate

28 December 2026. **Research draft awaiting independent review.** [Download the replay files and logs](qutrit-perturbation-verification.zip). The project reports a passing verifier run. The publication check reproduced the parameter comparison from the pinned source and patch. It did not repeat the complete block verification. Computer-assisted proof using Islam Faisal's [arXiv:2611.34921v2](https://arxiv.org/pdf/2611.34921v2#page=6) and [versioned source](https://arxiv.org/src/2611.34921v2). The result improves the full rational parameter of that particular certificate by a small amount. No priority claim or independent implementation of the representation theory is intended.

## Result

For $F$ the qutrit swap write $\rho(t)=(I-tF)/(9-3t)$. Every state
$$
                   1/3<t\le3438887/10000000
$$
in this family has negative partial transpose and is undistillable for every number of copies. Equivalently, for every $n\ge1$ and every complex $3^n$-by-$3^n$ matrix $C$ of rank at most two,
$$
       \sum_{J\subseteq[n]}(-t)^{|J|}\|\operatorname{Tr}_J C\|_F^2\ \ge\ 0.
$$
Here $t=-\alpha$. The result leaves the all-copy endpoint $1/2$ open. It uses no finite-copy endpoint result. The all-copy *existence* of NPT bound entanglement is from the cited work.

The comparison in [Faisal, Table II and §VII A](https://arxiv.org/pdf/2611.34921v2#page=15) must use the underlying certificate. The simplified fraction $543/1579$ in Theorem 2(c) is lower. More precisely, with $t_0$ read from the original d3.json and $t_1$ from the reconstructed file, the following strict bounds hold by integer multiplication.
$$
 \frac{543}{1579}<t_0=0.343888663118366\ldots
 <0.3438887<t_1=0.343888703664008\ldots,\quad
 4.05\,10^{-8}<t_1-t_0<4.06\,10^{-8}.
$$
The smaller-denominator $1705/4958$ also lies strictly between $t_0$ and $t_1$.

## Construction

Retain the eight input sectors, the source vector $u$, and the ordering of bases in Faisal's d3.json. Write $V=u\otimes I$, $J$ for the product Choi operator, and $Q$ for the auxiliary operator in [conditions (5)](https://arxiv.org/pdf/2611.34921v2#page=6). In each of the matched sector pairs $(i,i)$, one local map is $g(a\,\mathrm{Tr}(\cdot)I+A)$, the other $h(b\,\mathrm{Tr}(\cdot)I-A^{\mathsf T})$, where $A$ traces out all but one leg of $\mathrm{Sym}^k(\mathbb C^3)$. The two orientations are exchanged between flags. The letters $a,b$ here refer to the positive and transposed reductions in that order.

Change $g,a,b$ to $g(1+s),a+x/(1+s),b+y/(1+s)$. Leave $h$ unchanged. Use the table in units of $10^{-9}$.

|sector indices, starting at 0|$k$|$s$|$x$|$y$|
|---|---:|---:|---:|---:|
|0,1|80|0|0|0|
|2,3|17|267|−253|32|
|4,5|8|−1219|1304|−86|
|6,7|6|984|−971|−254|

In the joint representation let $P$ be the orthogonal projector onto the isotypic components of highest weights $(1,1,0)$ and $(2,0,0)$ on the matched pairs. These are the exterior and symmetric squares in the output, respectively. The input vector is invariant. Thus $PV=V$. On these pairs both the old and the new Choi operator commute with $P$. Other pairs have no source component or cross terms. Put
$$
                        Q'=Q+P(J'-J)P.
$$
Then $(J'-Q')V=(J-Q)V=0$. The remaining tests are semidefinite inequalities. The highest-weight coordinates split as a direct sum across matched sector pairs, also in the pivot basis because keys are ordered first by pair. This allows the update on each pair to be computed separately. The final check reconstructs all blocks directly from the changed file and does not assume the two-block argument or a formula for the output.

An additional scalar check uses $c_i$ from the source vector, $d_k=(k+1)(k+2)/2$. With the new coefficients the identity and negative swap parts contributed by sector $i$ are
$$
 d_k c_i^2 gh\left(ab+(b-a)/3-\frac{k-1}{12k}\right),\qquad
 d_k c_i^2 gh\frac{k+3}{12k}.
$$
Indeed the occupation $m_j$ of a uniformly sampled triple of sum $k$ has mean $k/3$, with $\mathbb E m_i m_j=k(k-1)/12$ for distinct $i,j$. These moments follow by differentiating the geometric generating functions for the three occupations. The diagonal contraction of the two reductions averages $m_i m_j/k^2$, the exchange contraction averages $m_i(m_j+1)/k^2$. The quotient of summed swap and identity parts gives $t_1$.

## Exact proof and replay

The file trial47-delta.json stores the altered maps, the rational upper-triangular increments to the two canonical forms, and the claimed state. The standard-library script patch_werner.py applies these to the pinned d3.json. The reconstructed 10,694,076-byte JSON has SHA-256
`f63c23a37c4e51819ea08c0fae98f9d2cfceb458095f089e50766f859c6f863b`. The full rational numbers are in its state fields, with $t=b/a$.

Download the [source tarball for v2](https://arxiv.org/src/2611.34921v2) to source.tar.gz in a fresh copy of the verification directory. Its SHA-256 is
`d8eeed7e764cdb6f356eb8b77d13d2e5be06cff0bb870956caf8159c617874e1`. The archive and its code are external inputs. With Python 3.12, run

    python -B unpack_faisal.py source.tar.gz
    python -B patch_werner.py trial47-delta.json work/trial47.json
    python -B references/faisal/code/verify.py work/trial47.json
    python -B check_comparison.py

The unmodified verifier checks the local maps, computes the ratio directly from the maps, establishes $J'\pm Q'\succeq0$ on 139 highest-weight blocks each and $(J'-Q')V=0$, and checks the output transpose of $Q'$ on 145 blocks. The output transpose is the full transpose of the input transpose. The omitted $Q'$ blocks vanish. See trial47-verify.log for the passing run and faisal-pins.log for file hashes. [Faisal, Lemmas 2 and 3](https://arxiv.org/pdf/2611.34921v2#page=6) now imply undistillability at $t_1$. The diagonal nonuniform input coefficients are absorbed into one local map by the congruence described in §VII A. The output is positive definite and its partial transpose has negative eigenvalue $(1-3t_1)/(9-3t_1)$. Mixing with the separable state at $t=1/3$ covers the interval. Such mixing can be performed on independent copies by local operations, so no general convexity of undistillability is needed.

### Secondary checks

The following optional scripts need python-flint 0.9.0, NumPy 2.5.4 and SciPy 1.18.1. They are separate from the proof replay above. To repeat the two baseline checks and test the altered blocks, run

    python -B source_recheck.py 3
    python -B source_recheck.py 8
    python -B werner_sector.py
    python -B check_trial47.py --delta

The first two runs check the original qutrit and dimension-eight data, including the inputs used elsewhere for quantitative stability. Each rational matrix fed to the source PSD test is also checked by clearing denominators and requiring all coefficients of $\det(xI+M)$ nonnegative. A symmetric matrix has only real eigenvalues. A negative eigenvalue would give a positive root, impossible for a monic polynomial with nonnegative coefficients. The order of vanishing at zero gives the nullity. The two tests share the construction of their matrices. In the qutrit input nine output-transpose blocks have kernels, all at first coordinate at least 45. None is moved here. trial47-check.log records the second test on all 109 changed blocks, comprising 52 plus, 50 minus and seven transpose forms. The numerical search in werner_tune.py is optional.
