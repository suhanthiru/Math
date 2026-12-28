# A uniformity reduction at a positive fraction of all sites

28 December 2026. This is an equivalence for the **all-copy** qutrit
Werner endpoint. It imposes a linear number of maximally mixed sites
on a hypothetical counterexample after encoding. It does not establish
the endpoint at four copies or at arbitrary copy count.

Let $q_N(C)=\sum_{S\subseteq[N]}(-1/2)^{|S|}
\|\operatorname{Tr}_S C\|_F^2$, and call a subspace t-uniform if
every unit vector in it has marginal $I/3^{|S|}$ on every subset S
of at most t sites. Vectors here can be complex even when the subspace
has a real orthonormal basis. Define
$$
 h(x)=-x\log(x/2)-(1-x)\log(1-x),\qquad
 h(\tau)=\log(6/5),\qquad 0<\tau<2/3.
$$
The logarithms are natural. The root is unique by monotonicity and
$0.036592<\tau<0.036593$. Put $t_N=\lfloor\tau N\rfloor$.

## Theorem

If some finite copy count has a negative complex rank-at-most-two
witness, there exists $c>0$ such that **every sufficiently large N**
admits a real rank-two orthogonal projector $P_N$ with $t_N$-uniform
range and
$$
                   q_N(P_N)\le -c\sqrt N(5/6)^N.                 \tag{1}
$$
In particular, to prove the all-copy endpoint it suffices on any
unbounded set of N to show
$q_N(P)\ge-o(\sqrt N(5/6)^N)$
uniformly for just those projectors. Conversely the endpoint implies
this bound with zero error. Both parities of N are allowed.

More generally, for fixed $0\le b<1/2$ one can replace $t_N$ by
$$
       \left\lfloor\tau N+\frac{b\log N}{\log(2(1-\tau)/\tau)}\right\rfloor
$$
and $\sqrt N$ in (1) by $N^{1/2-b}$. The proof below covers both versions.

The starting point is the projector dilation and balancing of
[Mishra and Senthilkumar, Proposition 4′ and Theorem 14″](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md)
and their [realification theorem R](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/real-balanced-reduction/README.md).
Their [discussion of weight enumerators](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/OBSTRUCTIONS.md)
reports finite linear programs in which the uniformity needed to
prove positivity is substantially higher than the fraction here.
The proof below uses an intersecting ternary code, independence on
small coordinate sets and a weighted rather than worst-case count
of the unwanted terms. No optimality of $\tau$ is claimed.

## 1. A fixed real projector suffices as input

For completeness, start with a negative matrix of rank two. Rank one
cannot be negative because the form on $xy^*$ is the expectation of
$(I-F/2)^{\otimes n}$ on $x\otimes y$, with F the swap. Given
singular terms $\sigma_i u_i v_i^*$, put $\lambda=2\sigma_1$ and
choose $\alpha_i+\beta_i=\lambda,\ \alpha_i\beta_i=\sigma_i^2$ with
both positive. Form the orthogonal vectors
$w_i=\sqrt{\alpha_i}u_i\otimes|0^r\rangle+
\sqrt{\beta_i}v_i\otimes|1^r\rangle$, each of squared norm $\lambda$.
For $D=\sum_i w_iw_i^*$, the two off-diagonal blocks contribute
twice the original negative value and the diagonal part contributes
$2^{-r}q_n(\sum_i\alpha_i u_i u_i^*+(-1)^r\sum_i\beta_i v_i v_i^*)$.
This follows directly from the matrix units on each added site. Thus
$D/\lambda$ is a negative rank-two orthogonal projector for large r.

To make a projector $P=\sum_i p_i p_i^*$ real, use
$f=3^{-1/2}\sum_{j=0}^2 e^{2\pi i j/3}|jj\rangle$ and $g=\bar f$.
Replace its orthonormal columns by
$(p_i\otimes f^{\otimes r}+\bar p_i\otimes g^{\otimes r})/\sqrt2$.
They are real orthonormal. In order $ff^*,gg^*,fg^*,gf^*$ the
two-site Gram matrix of the form has diagonal
$11/12,11/12,2/3,2/3$ and only two nonzero off-diagonal entries,
$-1/12$ in the leading pair. This is obtained by tracing each
dyad on the two single sites and both sites. Hence the new value is
$(11/12)^r q(P)/2+O((2/3)^r)$, negative for large r. Fix one such
real projector on k sites. The count k stays fixed below, with no
requirement that it be small.

## 2. Ternary labels and the transfer bound

Take $n=N-k$ auxiliary sites, an integer $m\ge3k$, and an
$n\times m$ matrix A over $\mathbb F_3$. The $K=3^{m+1}$ labels
$x=(\lambda,s)\in\mathbb F_3^m\times\mathbb F_3$ have words
$c_x=A\lambda+s\mathbf1$. We use the following properties.

1. Every nonzero label has word of weight greater than $t_N$.
2. Every two nonzero labels have words with intersecting supports.
3. In the last $m-3k$ columns of A every subset of at most $t_N$
   rows is independent.

Choose real product orthogonals $U_\lambda$ on the k data sites,
depending only on the first $3k$ coordinates, which depolarize
the whole space when those coordinates are uniform. A construction
is given below. Use the real isometry
$$
                 Vp=K^{-1/2}\sum_x U_\lambda p\otimes |c_x\rangle.
$$
Injectivity follows from property 1. Every marginal on at most $t_N$
sites loses all cross terms by the same property. Conditional on the
first $3k$ coordinates and s, the retained flag values are independent
uniform by property 3. The data average is maximally mixed. Thus the
**entire image** of V is $t_N$-uniform.

For words x,y in label notation put $a(x-y)=n-\operatorname{wt}(c_x-c_y)$.
Define
$$
                  L(A)=\sum_{\nu\ne0,\ r\in\mathbb F_3}2^{-a(\nu,r)}.
$$
For every complex matrix C on the original k sites, the following
estimate holds simultaneously.
$$
 \left|q_N(VCV^*)-\frac2K q_k(C)\right|
 \ \le\ \left(2^{-n}+\frac{L(A)}K\right)\|C\|_F^2 .               \tag{2}
$$

Indeed the single-site flag matrix units have pairing
$\delta_{iu}\delta_{jv}-\delta_{ij}\delta_{uv}/2$
between $|i\rangle\langle j|$ and $|u\rangle\langle v|$.
For a nonzero pairing with the ordered label pair $(x,y)$, $x\ne y$,
every flag coordinate where its words differ must have the same
ordered symbols in the other pair $(x',y')$. Hence the word of
$x-x'$ has support disjoint from that of $x-y$, forcing $x=x'$
by property 2. Likewise $y=y'$. Each such isolated block has
weight $2^{-a(x-y)}$. For equal $\lambda$ and different s the
weight is one, and there are $2K$ such ordered pairs. Each gives
$q_k(C)$ before the common $K^{-2}$ factor by local unitary
invariance. Every difference $(\nu,r)$ with $\nu\ne0$ occurs K
times, with absolute data value at most $\|C\|_F^2$ since the
single-site matrix of the form has operator norm one. The K diagonal
blocks have all $K^2$ mutual pairings of absolute flag value $2^{-n}$.
The same operator norm bounds the polarized data terms. This proves (2).

For the real twirl take three independent rotations at each data site,
in order about $e_0,e_1,(1,1,1)/\sqrt3$, each with angle uniformly in
$0,2\pi/3,4\pi/3$. Averaging conjugation about a unit axis u projects
onto the span of $I, [u]_\times, uu^T-I/3$. Here $[u]_\times$ is
the matrix of cross product by u. The assertion follows by restricting
to the axis and its orthogonal plane, or by diagonalizing the rotation
with its three distinct eigenvalues over the complex numbers. Skew
and symmetric parts stay separate. The first two axes are perpendicular,
so the skew term vanishes. The traceless symmetric generators of the
last two axes have inner product $(1/\sqrt3)^2-1/3=0$.
Thus the 27 products depolarize exactly, using three ternary seed
coordinates. Independent copies depolarize the data.

## 3. Existence with controlled error

Write $\eta=1/2-b>0$. Take
$$
       m=\left\lceil\frac{n\log(6/5)-\eta\log n}{\log3}\right\rceil+D
$$
with D a fixed sufficiently large integer depending on k and b.
Thus $K=\Theta((6/5)^n n^{-\eta})$.
Choose A with independent uniform entries. The ternary volume
$$
    V(n,t_N)=\sum_{j=0}^{t_N}\binom nj2^j
       =O_{k,b}\big(n^{-\eta}(6/5)^n\big)                          \tag{3}
$$
follows as follows. Consecutive summands in reverse order have ratio
$j/[2(n-j+1)]$, bounded away from one. Stirling's bounds give the
last summand $O(n^{-1/2}\exp(n h(t_N/n)))$. Concavity of h gives
$n h(t_N/n)\le n h(\tau)+h'(\tau)(t_N-\tau n)$, where the final
term is at most $b\log N+O_k(1)$. This proves (3).

For property 3, any nonzero combination of at most $t_N$ rows is
zero on the last columns with probability $3^{-(m-3k)}$.
The union bound is at most $V(n,t_N)3^{3k-m}<1/4$ for sufficiently
large D. For property 1 a label with nonzero $\lambda$ has independent
uniform symbols. Failure has probability at most
$K V(n,t_N)3^{-n}=o(1)$, since $(6/5)^2/3<1$.
A nonzero pure shift has full weight.

For property 2 a pair of independent seed vectors has disjoint
supports with probability $(5/9)^n$, because each coordinate has
at least one zero in five of nine equally likely pairs. For two
nonzero proportional seed vectors, if the shifts are inconsistent
with the proportionality, the probability is $(2/3)^n$. With
consistent shifts it is $(1/3)^n$. There are at most $6K$ such
ordered pairs. A pure shift meets any word of positive weight.
Consequently the additional failure probability is at most
$$
             K^2(5/9)^n+6K(2/3)^n=o(1),
$$
since $(6/5)^2(5/9)=(6/5)(2/3)=4/5$.

Finally, for each nonzero $\nu$, the count $a(\nu,r)$ is binomial
with parameters $n,1/3$. Hence
$$
                  \mathbb E L(A)=(K-3)(5/6)^n=O(n^{-\eta}).
$$
By Markov's inequality the probability of exceeding four times this
mean is at most $1/4$. All desired conditions therefore hold together
for some A at every sufficiently large n. Equation (2) now gives
$$
    q_N(VCV^*)=\frac2K q_k(C)+O((5/6)^n)\|C\|_F^2 ,
$$
since $K2^{-n}\to0$ and $2^{-n}\le(5/6)^n$.
For the fixed negative real rank-two projector from Section 1 the
leading term dominates by a factor of order $n^\eta$.
The isometry preserves reality and the projector property. Absorbing
the fixed k into the constant proves (1) and its stated strengthening.

## 4. Checks and limitations

Run Python with NumPy and assertions enabled.

    python -B check_uniform_flags.py

Integer comparisons verify the root bracket after clearing exponents.
The twirl is checked on all nine matrix units over $\mathbb Q(\sqrt3)$.
Two direct five-site forms reproduce the complete transfer expansion
on a small intersecting code. A separate deterministic 100-flag
example for one original site has 19,683 labels, minimum distance 47
and independence on every pair of flag positions after fixing the
three data labels. The code checks all pairs of projective supports
and computes the exact coefficient of the error in (2) divided by
$2/K$, less than $1/1000$. This example illustrates two-uniformity
and the transfer bound. The asymptotic existence proof uses (3), not
the example. The tests contain no negative witness.

The reduction has no converse at a specified small number of sites.
In particular it cannot turn a four-copy question into a test on
uniform four-copy projectors alone.
