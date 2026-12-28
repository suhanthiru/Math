# A lower bound on the first odd swap level of a two-plane

28 December 2026. Analytic, with an arbitrary number of sites. This concerns the geometry of the range of a rank-two matrix. It does not assume a Werner sign at any copy count.

Let $x,y$ be orthonormal on $\bigotimes_{i=1}^n H_i$, with $2\le\dim H_i\le d$. Write $P_i^\pm=(I\pm F_i)/2$ for the symmetric and alternating projections on two copies at site $i$. Set
$$
 v=(x\otimes y-y\otimes x)/\sqrt2,\quad
 p_i=\|P_i^-\prod_{j\ne i}P_j^+v\|^2,\qquad \beta_d=\frac{d+2}{4d}.
$$
The $p_i$'s are the probabilities of seeing just one alternating outcome, at $i$, in the joint local swap measurement. They are independent of the choice of orthonormal basis of the plane. Related swap probabilities for equal qubit inputs are discussed in [the parallelized SWAP test and weight enumerators](https://arxiv.org/abs/2406.18280).

**Theorem.** For $n\ge2$,
$$
                 \sum_i p_i\ge \frac n2\,\beta_d^{\,n-2}.                      \tag{1}
$$
For qubits this is sharp. The pair $x=0^{\otimes n},y=1^{\otimes n}$ gives probability $2^{1-n}$ for each pattern of odd cardinality and zero for the others. This follows by expanding into the two normalized vectors $(01\pm10)/\sqrt2$ at each site.

For a frame $a=(x\otimes0+y\otimes1)/\sqrt2$ with auxiliary qubit $Q$, let
$$
 w_i=\|P_Q^- P_i^-\prod_{j\ne i}P_j^+a^{\otimes 2}\|^2=p_i/4.
$$
In any dimension $w_i$ is the squared symmetric coefficient norm of $L(z)\wedge R(z)$, where $L,R$ are the two columns of the frame contracted against common covectors on the other sites. This is the determinant in [row-gap.md](row-gap.md) with all its exterior coordinates retained. For four qutrits (1) gives
$$
                \sum_i p_i\ge25/72,\qquad \max_i w_i\ge25/1152 .
$$
This holds with unrestricted support, including full local rank at every site.

## 1. The expected number of symmetric outcomes

Write $\rho$ for the reductions of $aa^*$, and $b_i=\langle v,P_i^- v\rangle$. Using $P_Q^-$ in $a^{\otimes2}$ selects $v$ with probability $1/4$. Expansion of the two swaps gives
$$
 b_i=\tfrac12-\operatorname{Tr}\rho_i^2+\operatorname{Tr}\rho_{iQ}^2
    =\tfrac12-\tfrac12\operatorname{Tr}\rho_i^2
                  +\tfrac12\sum_{\alpha=0}^2\|T_{i\alpha}\|_F^2,
 \qquad T_{i\alpha}=\operatorname{Tr}_Q[(I\otimes\sigma_\alpha)\rho_{iQ}],
$$
where the $\sigma_\alpha$'s are the three Pauli matrices. The second equality is the Pauli expansion. Each $T_{i\alpha}$ is traceless Hermitian because $\rho_Q=I/2$. Hence $\|T_{i\alpha}\|_F^2\le\|T_{i\alpha}\|_1^2/2$ by separating its positive and negative eigenvalues. The 1-norm is trace norm.

Let $S_{i\alpha}$ be the sign of $T_{i\alpha}$, using $+1$ on its kernel. For three distinct sites $i_\alpha$, the three observables $S_{i_\alpha,\alpha}\otimes\sigma_\alpha$ anticommute pairwise and square to the identity. Their expectations in $a$ are $\|T_{i_\alpha,\alpha}\|_1$. The sum of squared expectations is at most one, as is seen by squaring the sum of the observables weighted by those expectations. Taking the triples $i_\alpha=j+\alpha\bmod n$ for $n\ge3$ gives
$$
 \sum_{i,\alpha}\|T_{i\alpha}\|_1^2\le n,\qquad
 \sum_i(1-b_i)\ge\frac n4+\frac12\sum_i\operatorname{Tr}\rho_i^2
                              \ge n\beta_d .                                    \tag{2}
$$
These estimates also apply to smaller local supports.

## 2. Removing one symmetric site

For $n=2$ the unit wedge is globally alternating, so exactly one site alternates. For the induction let $c_{n-1}$ be a lower bound on the probability of exactly one alternating site for any unit wedge on $n-1$ sites. At a chosen site $j$ express the symmetric projection as
$$
                 P_j^+=\frac{d_j(d_j+1)}2\int |zz\rangle\langle zz|\,d\mu(z),
$$
with $d_j=\dim H_j$ and Haar probability on unit vectors. For any $z$, contracting $v$ on both copies at that site gives a scalar multiple of a unit wedge on the remaining sites or zero. Indeed the two contracted vectors can be orthonormalized without changing their exterior direction. Thus, after integration,
$$
                \sum_{i\ne j}p_i\ge c_{n-1}(1-b_j).
$$
The left side sums exactly those singleton patterns that are symmetric at $j$. Summing over $j$ and using (2) gives
$$
             (n-1)\sum_i p_i\ge c_{n-1}\sum_j(1-b_j)\ge c_{n-1}n\beta_d .
$$
Starting at $c_2=1$ proves (1). The argument also gives the purity-dependent refinement with $\frac14+\sum_i\operatorname{Tr}\rho_i^2/(2n)$ in place of the last factor $\beta_d$.

## 3. Checks

Run `python -B check_single_swap.py` with check_adaptive.py and NumPy. The script projects the full wedge directly, checks the Pauli and purity identities, anticommuting estimates, change of basis and recurrence, and tests qubit equality. The 65 tests in check_single_swap.log have maximum discrepancy below $1.1\cdot10^{-14}$. These tests are separate from the proof. No optimality assertion is made here for $d>2$.
