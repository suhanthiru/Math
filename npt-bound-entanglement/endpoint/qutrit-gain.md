# A larger all-copy interval for the qutrit Werner state

28 December 2026. **Research draft awaiting independent review.** [Download the replay files and logs](qutrit-gain-verification.zip). The project reports a passing verifier run. The publication check reproduced the parameter comparison from the pinned source and patch. It did not repeat the complete block verification. Computer-assisted result using the criterion, representation code and original qutrit data of Islam Faisal, [arXiv:2611.34921v2](https://arxiv.org/pdf/2611.34921v2#page=6). A compact rational patch and a standard-library replay are provided. The improvement is relative to the exact data in that version. I make no claim of priority or global optimality.

## 1. Claim

For swap $F$ on two qutrits define $\rho(t)=(I-tF)/(9-3t)$, where $t=-\alpha$. Put
$$
                       T=\frac{17194889}{50000000}=0.34389778.
$$
For $1/3<t\le T$, $\rho(t)$ is NPT and undistillable for every number of copies. In matrix terms, for every $n\ge1$, $0\le t\le T$ and complex matrix $C$ of rank at most two on $n$ qutrits,
$$
          \sum_{J\subseteq[n]}(-t)^{|J|}
                         \|\operatorname{Tr}_J C\|_F^2\ge0 .
$$
The matrix formulation follows by partial transposition, vectorization and the Schmidt-rank-two distillation criterion. Below $1/3$ the partial transpose itself is positive semidefinite. One smaller-integer example in this interval is
$$
                       (1483I-510F)/11817 .
$$
The unrestricted all-copy endpoint $t=1/2$ remains open. The earlier four-copy endpoint argument is separate. The existence of NPT bound entanglement is already established in the cited preprint.

The original comparison is the unrounded data of [Faisal, §VII A, Table II](https://arxiv.org/pdf/2611.34921v2#page=15). Theorem 2(c) separately gives the simplified $543/1579$. Denote the full parameter in the original JSON by $t_0$, and the parameter of the new rational certificate by $t_*$. Integer arithmetic gives
$$
   0.34388866311836<t_0<0.34388866311837,\qquad
   0.34389778010252<t_*<0.34389778010253,\qquad
   9.11698\,10^{-6}<t_*-t_0<9.11699\,10^{-6}.
$$
By direct substitution $\rho(T)$ has partial-transpose eigenvalue $-1584667/398415333$. Neither the search nor the conclusion assumes conjectured sharp minima.

## 2. What the certificate proves

Use [Faisal's conditions (5) and Lemmas 2 and 3](https://arxiv.org/pdf/2611.34921v2#page=6). Let $J$ be the Choi operator of the product of the two local completely positive maps. The invariant real input $u$ gives $V=|u\rangle\otimes I$. It suffices that a Hermitian $Q$ satisfy
$$
 J-Q\succeq0,\qquad J+Q\succeq0,\qquad Q^{\Gamma_{\rm out}}\succeq0,
 \qquad (J-Q)V=0,\qquad V^*JV=c(I-t_*F),\quad c>0.
$$
Indeed the output partial transpose is the full transpose of the input partial transpose. The nonuniform coefficients of $u$ can be absorbed into one map by input congruence, as in [§VII A](https://arxiv.org/pdf/2611.34921v2#page=16). The output is positive definite. The cited lemmas then give undistillability for all tensor powers. In particular this deduction does not extrapolate from any finite number of copies.

The patch retains the eight sectors and source vector of the original qutrit data. It changes the trace and reduction coefficients on matched flags and 130 of the 139 forms of $Q$ in the canonical highest-weight bases. The remaining forms are identical. The patched file specifies $t_*$ as the ratio of the integers in its state fields. The independent scalar contraction in check_comparison.py and the source check from the actual maps both recover this rational value. The file suffix 44 is the largest first coordinate of a highest weight allowed to move in the search.

For the final implication mix $\rho(t_*)$ with the separable Werner state at $t=1/3$. That state is the twirl of a product of two orthogonal vectors. In the normalized family $-\operatorname{Tr}(F\rho(t))=(3t-1)/(3-t)$ increases strictly and is affine in the state. The mixture thus covers all intermediate parameters, and can be prepared independently from each source copy by local operations and shared randomness.

## 3. Reproducible proof

The primary test needs Python 3.12 and the standard library. Download the [pinned v2 source tarball](https://arxiv.org/src/2611.34921v2) as source.tar.gz beside the supplied scripts. The code and the original certificate are external inputs. The extraction script accepts only the exact archive specified below.

    python -B unpack_faisal.py source.tar.gz
    python -B patch_werner.py gain44.json work/gain44.json
    python -B check_comparison.py gain44.json 0.34389778
    python -B references/faisal/code/verify.py work/gain44.json

The input and output SHA-256 values are

|File|SHA-256|
|---|---|
|source.tar.gz|d8eeed7e764cdb6f356eb8b77d13d2e5be06cff0bb870956caf8159c617874e1|
|code/certificates/d3.json|8c60991127edb41274b586aff86abcf233ee40e8865256ccb97f73535b5b7a36|
|gain44.json, the patch|57e71120bd10520518c845a849bef927bb77c3c296c49b5f44b9334f5530503d|
|work/gain44.json, the complete certificate|7f3b7b7a1d4915638ff17038db1c644170a822ab1eeb71072eae7518ff68ae46|

The source verifier uses exact rational representation calculations and fraction-free elimination. It checks complete positivity, reconstructs the output ratio, checks 139 forms each of $J-Q$ and $J+Q$ and the zero equations, and then checks all 145 transpose forms. The run in gain44-verify.log passed all tests. The auxiliary rank, conditioning and search calculations are unnecessary for this replay.

## 4. Second exact calculation

The additional program check_gain.py reads the final patch afresh and does not use a numerical search vector. It reuses the original representation routines and the original replay's bases. It is a cross-check, with shared dependencies. With python-flint 0.9.0, NumPy 2.5.4 and SciPy 1.18.1, from the same directory run

    python -B source_recheck.py 3
    python -B werner_sector.py
    python -B -c "from werner_recouple import store_reduced, check; store_reduced(44); check(44)"
    python -B check_gain.py gain44.json --base

The first step replays the original certificate and stores its exact forms. At each weight of a matched pair, write $G$ for the Gram matrix of the tops basis. The corresponding local Choi factors, omitting positive scalar factors $g,h$, have spectra contained in
$$
               \{a,a+(k+2)/k\},\qquad \{b-1,b+1/k\}.
$$
Here the conventions are $g(a\,\mathrm{Tr}(\cdot)I+A)$ and $h(b\,\mathrm{Tr}(\cdot)I-A^{\mathsf T})$, with $A$ the one-particle reduction from the symmetric power of degree $k$. Indeed the first reduction has Choi operator $X^*X/k$, for $X=\sum_i a_i\otimes\langle i|$ with the bosonic annihilators. Then $XX^*=(k+2)I$ on degree $k-1$. The transposed reduction has Choi $(Y^*Y-I)/k$ for $Y=\sum_i a_i^*\otimes\langle i|$, with $YY^*=(k+1)I$ on degree $k+1$. The four products of the old local eigenvalues are distinct here. Lagrange interpolation in the matrix $G^{-1}J/(gh)$, where $J$ now denotes the old form on this pair, gives the joint spectral projectors. Multiplication by the new eigenvalues and $G$ recovers the updated Choi form directly.

To recouple the transpose, the input modules of a pair have highest weights $(m,0,-m)$, $0\le m\le k$. For a pair of such irreducible summands the change of forms under output transpose depends on those weights and the attached outputs. In the projection formula in the source code, the two scalar input norms from the projections cancel the two inverse scalar norms in the inverse Gram factors. Consequently a single pair of test flags of degree 46 suffices to compute the coefficients for all changed weights. In the first coordinate the original output attaches between zero and two units to $m$, and the dual output subtracts between zero and two. A change with first coordinate at most 44 therefore reaches dual first coordinate at most 44. A dual first coordinate at most 40 receives contributions only from original first coordinates at most 44. The coefficient table is computed on matrix units between the two flags, then reused across all flag pairs, omitting unavailable summands. The source verifier in §3 needs none of these shortcuts.

The second calculation reproduces 121 complete original transpose blocks exactly. It checks the 139 pairs of new Choi inequalities and both seed kernels, then verifies all 133 changed transpose blocks. Twelve transpose forms are unchanged. The PSD test clears denominators and checks every coefficient of $\det(xI+M)$ by integer arithmetic. For real symmetric matrices this is sufficient and necessary, since any negative eigenvalue gives a strictly positive root. See check_gain44.log.

## 5. A neighborhood with a common source

For every $0\le t<T$, every trace-one Hermitian matrix $\sigma$ satisfying
$$
             \|\sigma-\rho(t)\|_{\rm op}
                     \le \frac{1-t/T}{5(9-3t)}
$$
is preparable from one copy of $\rho(T)$ by local operations and shared randomness. This also covers arbitrary products of different states in those neighborhoods. In particular for $t=343897/10^6$, a ball of operator radius $1/18000000$ consists of NPT undistillable states.

To prove this, let $E=(9-3t)(\sigma-\rho(t))$. Then
$$
 (9-3t)\sigma=(t/T)(I-TF)+(1-t/T)(I+E/(1-t/T)).
$$
For a Hermitian $H$ with $\|H\|_{\rm op}\le1/5$, the second-moment identity of a random unit vector $x$ in $\mathbb C^3$ yields
$$
 I+H=3\int |x\rangle\langle x|\otimes
  \left[I+4\langle x|H|x\rangle-\operatorname{Tr}_1 H\right]\,dx .
$$
Complete $x$ to an orthonormal basis. The perturbation inside the brackets is three times its compression at $x$ minus the compressions at the two remaining vectors. Its operator norm is at most one, so this is a separable decomposition. Normalize both terms by trace and adjust the classical probabilities. For the numerical ball the allowed radius is $2600000/45671396257567>1/18000000$. The swap expectation changes by at most $9/18000000$, smaller than $31691/2656103$, its initial negative magnitude. Since $F^\Gamma\succeq0$, negativity implies NPT.
