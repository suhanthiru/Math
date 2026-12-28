# Third-level symbols in the Schur correction for W states

28 December 2026. This is an obstruction to a class of certificates for
the qutrit Werner endpoint. It includes **four** copies. None of the
negative numbers here is a negative value on a physical rank-two input.

Use the [Schur test](../draft.md) with the transpose on the second
factor, $H=(\mathbb C^3)^{\otimes n}$, $M=(I-\Phi/2)^{\otimes n}$,
$P=M^\Gamma=(I-F/2)^{\otimes n}$, where $\Phi=|\Omega\rangle
\langle\Omega|$ and $\Omega=00+11+22$ in ket notation. Group by
party. Use the real vector $p=W_n=\sum_i e_i$, with $e_i$ the
word of a single 1 among zeros. Put
$$
 V=p\otimes I,\qquad D=V^*MV,\qquad R=MV D^{-1} V^* M .
$$
The inverse exists by $P\succeq2^{-n}I$ and evaluation on products.

For a fixed subset $B$ of r sites let $L_B$ be the subspace with
the row word entirely binary and the column word binary except for the
symbol 2 exactly on B. Write $\Pi_B$ for its projection.

**Theorem.** For $(n,r)=(4,1)$ and also whenever $r\ge1$ and
$5r<2n-4$, the compression of $P-R^\Gamma$ to $L_B$ has a
strictly negative quadratic value. Consequently every correction
$S$ with
$$
              S\succeq0,\qquad P-(R+S)^\Gamma\succeq0
$$
must have **negative partial transpose on every one of the indicated
compressions** $\Pi_B S\Pi_B$. In particular even
an arbitrary positive correction confined to the binary subspace of
both words cannot work. The conclusion also applies with the
additional condition $P+(R+S)^\Gamma\succeq0$. This matters for
tensoring certificates. The result does not rule out unrestricted
corrections.

For the implication, $\Pi_B$ is a product projection with real
column part, so compression by it commutes with partial transpose.
A vector testing strictly negative in the theorem must have a
strictly negative expectation against the compressed partial transpose
of S as well. More quantitatively, if its value is $-\delta$ and its
largest two Schmidt coefficients are $\sigma_1,\sigma_2$, then
$\operatorname{Tr}(\Pi_B S)\ge\delta/(\sigma_1\sigma_2)$.
Indeed the smallest eigenvalue of the partial transpose of its
rank-one outer product is $-\sigma_1\sigma_2$, by taking symmetric
and antisymmetric pairs in Schmidt coordinates. The trace bounds add
across distinct B since these projections are orthogonal.
On two copies a correction confined to two local levels suffices in
the [pair construction](../draft.md). The starting observation for
the calculation below is the binary obstruction to the uncorrected
test by [Mishra and Senthilkumar, Proposition 7](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L313-L337).
We test different subspaces with prescribed nonempty B.

## Removing the fixed symbols

Put $k=n-r$ and order the sites with B last. Denote the empty
excitation by 0. A basis state written $(f,x,y)$ stands for
$(x f)\otimes(y\,2^r)$, with x and y binary words on k sites.
Here f is the binary vacuum on r sites or one of its r single
excitations. Write $V_z=z\otimes I$ on the k sites, $M_k$ for
their form and $D_z=V_z^*M_k V_z$.

Since the reference is binary, $MV$ preserves the set of occurrences
of a 2 in the **input column** as the sites of a column 2 and a
different row symbol in the output. This follows from the two
summands of $I-\Phi/2$. Thus D has no coupling between distinct
patterns of input 2's. At every site of B the identity is the only
surviving summand. On that column sector of D one obtains
$$
            D_B=D_{W_k}+rD_0,
$$
restricted to binary input words on the remaining sites. It is
equivalent to use the inverse on the full k-qutrit space there,
since the binary subspace is reducing. Define the row vector
$h_f(x,y)=\langle xy|M_k V_z$, taking $z=W_k$ if $f=0$ and
$z=0$ (the vacuum ket) otherwise. The required entry between
$(f,x,y)$ and $(g,x',y')$ equals
$$
  [f=g]\,\langle xy|P_k|x'y'\rangle
       -h_f(x,y')D_B^{-1}h_g(x',y)^* .                         \tag{1}
$$

## A family with a linear number of third symbols

For a two-set S let $e_S$ be its binary word. Use the three sums
of basis states
$$
 A=\sum_{|S|=2,\ i\in S}(0,e_S,e_i),\quad
 J=\sum_{|S|=2,\ i\notin S}(0,e_S,e_i),\quad
 C=\sum_{f\ne0,\ i}(f,e_i,e_i).
$$
The last sum uses the r single excitations on B. Let $d=4k+3r+4$.
The Gram matrix of (1), in the order $A,J,C$, is
$$
 \frac{2k}{(2k+r)2^k}
 \begin{pmatrix}
 r(k-1)&-2(k-1)(k-2)&-r(k-1)\\
 -2(k-1)(k-2)&(k-1)(k-2)d&0\\
 -r(k-1)&0&kr
 \end{pmatrix}.                                                 \tag{2}
$$
Here is the count. In units of $2^{-k}$ the P term is diagonal
with entries $2k(k-1),6k(k-1)(k-2),kr$. Indeed A has a repeated
one and a single unmatched one. In J there are triples of states for
each three-set with diagonal 8 and off-diagonal 2. C has matching
words on the first k sites.

In the crossed rows of (1) the only possible input on k sites is the
vacuum, by the difference in the two numbers of ones. The corresponding
eigenvalue of $2^kD_B$ is $2k+r$. For the row indexed by $e_S$
and the crossed column $e_i$ the entry of $2^k h_0$ is
$-2[i\in S]$. For the excited spectator row with active word
$e_l$ the entry is $-[i=l]$. Thus in the same units the
subtracted matrix is
$$
 \frac{1}{2k+r}
 \begin{pmatrix}
 4k^2(k-1)&4k(k-1)(k-2)&2rk(k-1)\\
 4k(k-1)(k-2)&4k(k-1)(k-2)^2&0\\
 2rk(k-1)&0&kr^2
 \end{pmatrix}.
$$
For example each A state has k matching A partners, $k-2$
matching J partners and r matching C partners. Each J state has
$2(k-2)$ matching J partners. This proves (2).

Use the vector $kd A+2k J+(k-1)d C$. Eliminating C and J by
their positive diagonals in (2) shows that its sign is the sign of
$$
       rd-4k(k-2)=(2k+r)(3r+4-2k).
$$
This is negative precisely when $5r<2n-4$.

## Four sites

For $k=3,r=1$ also use
$H'=\sum_{i\ne j}(0,e_i,e_{\{i,j\}})$. In order $C,A,H'$, formula
(1) gives the Gram matrix
$$
 \frac{1}{1820}
 \begin{pmatrix}585&-390&126\\-390&390&-714\\126&-714&2886\end{pmatrix}.
$$
Its value on $3C+5A+H'$ is $-183/1820$.
The file mixed_anchor.py verifies the entire small matrix by (1)
using exact inversion of a $27\times27$ rational matrix. It builds
the local entries independently as $2\delta_{xz}\delta_{yt}-
\delta_{xy}\delta_{zt}$ for row xy and column zt, restoring the
power of two at the end. It also checks (2) on five cases, including
the zero at $k=5,r=2$.

    python -B mixed_anchor.py

Run with Python and python-flint and assertions enabled.
The transcript is mixed_anchor.log. The general sign test is analytic.
