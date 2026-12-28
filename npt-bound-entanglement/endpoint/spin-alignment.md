# Quantitative spin alignment from a one-sided restriction

28 December 2026. The theorem compares an arbitrary two-column map with a second map that uses local qubit planes on a set of sites. The other sites may carry arbitrary entanglement. The only Werner inequalities used here concern at most two copies. We use the symmetric coefficient norm from [variation.md](variation.md) and the analytic [single-swap estimate](single-swap.md).

## 1. Statement

Fix $k\ge1$ selected qutrits $J$, and $r=0,1,2$ further qutrits $K$. Write $n=k+r$ and
$$
 q_n(C)=\sum_{S\subseteq[n]}(-1/2)^{|S|}\|\operatorname{Tr}_S C\|_F^2.
$$
Let $A,B$ be arbitrary two-column arrays, with $B$ supported on fixed local planes at every site of $J$. Use bases making these the first two levels. There is **no restriction on $A$**. Set $a=\|A\|_F^2>0,\ b=\|B\|_F^2$. Include the column label $Q$ when treating an array as a vector. Define $G$ by applying the inverse of the antiunitary spin on $J,Q$ to each $K$-row of $B$. This means
$$
    B_t = E^{\otimes k}\overline{G_t}E^T,\qquad
    E=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
The matrices here are in the qubit coordinates, and $G_t$ is extended by zeros to the qutrit coordinates. With $s,t$ indexing spectator basis words, put
$$
 R=\sum_s |A_s\rangle\langle A_s|,\quad S=\sum_t |G_t\rangle\langle G_t|,
 \quad \eta=ab-\operatorname{Tr}(RS).
$$
In these expressions a row such as $A_s$ is a vector including all the $J,Q$ indices. For the determinant weights $w_j$ of [mixed-wedge.md](mixed-wedge.md), take
$$
     \gamma=\min_{j\in J}w_j(A)>0,\qquad W=\sum_{\ell\in K}w_\ell(A),\qquad
     c_{k+1}=\frac{k+1}{2}\left(\frac5{12}\right)^{k-1}.
$$

**Theorem.** The following bounds apply to arbitrary $k$ with $q=q_n(AB^*)$.
$$
 \eta\ \le\ \frac{k6^k}{c_{k+1}}\frac{a^2}{\gamma}
   \begin{cases}
        q & r=0,\$$1mm]
        5^k\{2^{r+1}q+6(b/a) W\} & r=1,2 .
   \end{cases}                                                        \tag{1}
$$
In particular $q\ge0$ in this setting. If $b>0$ and $\eta/(ab)=h\le1/2$, some unit vector $f$ on the selected qubits and $Q$ satisfies
$$
       \sum_s\|(I-P_f)A_s\|^2\le2ah,\qquad
       \sum_t\|(I-P_f)G_t\|^2\le bh,                                \tag{2}
$$
where $P_f$ is its orthogonal line projection. Indeed the top eigenvalue of $S/b$ is at least $1-h$ by pairing with $R/a$. Its top eigenvector $f$ is in the selected qubits. Since the other eigenvalues sum to at most $h$, pairing again gives $\langle f,Rf\rangle/a\ge1-2h$.

## 2. A polynomial energy

Contract the $J$ indices of $A,G$ against common covectors $z_j\in\mathbb C^3$. Write $U(z),N(z)$ for the resulting two-column matrices on $K$ and use $u_s,n_t$ for their rows. Define
$$
        D=\sum_{s,t}\|\det(u_s(z),n_t(z))\|_c^2.                     \tag{3}
$$
Each covector has degree two. The squared norm is the tensor norm after orthogonal symmetrization in the copies of each variable, with the polynomial coefficients understood in the induced metric. For degree $d$ in a qutrit covector, it is the average squared modulus over the unit sphere multiplied by $\binom{d+2}{2}$. Equivalently it is the standard complex Gaussian expectation divided by $d!$. These identities tensorize.

Let $V$ be $B$ contracted at the selected sites with the first two coordinates of $\bar z_j$ rotated by $E$, allowing an irrelevant common sign. Then $X=UV^*$ has the determinants in (3) as entries up to sign. In particular $D=6^k\mathbb E\|X\|_F^2$ on independent qutrit spheres. One has
$$
                  q\ge6^k\mathbb E q_r(X).                         \tag{4}
$$
To check this, at one selected site use a standard complex Gaussian covector, dividing the mean by two. On the two matched levels the resulting quadratic operation is the qubit form, the projection onto traceless matrices. On the extra row with the two retained columns it gives **one half** of the identity, since the third coordinate is independent and each retained coordinate has mean squared modulus one. There is no cross term between these parts by phases. The actual Werner form contributes the full identity on that row. Tensor over selected sites. For any pattern of extra rows and columns the contribution is nonnegative, by applying the qubit average on matched sites and the lower-copy sign on $K$ to each resulting rank-at-most-two matrix. This proves (4), including $q_0(X)=|X|^2$. The Gaussian factor $1/2$ becomes 6 on the sphere.

For $r=0$ this already gives $D\le q$. For $r=1,2$, the [one- and two-copy trace estimate](adaptive-qubit.md) gives $q_r(X)\ge 2^{-r}(\sigma_1(X)-\sigma_2(X))^2$. Set $m=\|U\|_F^2\le a$, and note $\|V\|_F^2\le b$. Since
$$
 \|X\|_F^2\le 2(\sigma_1(X)-\sigma_2(X))^2+3\sigma_2(X)^2,\qquad
 m\,\sigma_2(X)^2\le 2b\det(U^*U),
$$
we get $m\|X\|_F^2\le2^{r+1}a q_r(X)+6b\det(U^*U)$. The second inequality uses $\sigma_2(X)\le\sigma_2(U)\|V\|_{\rm op}$.

The mean $6^k\mathbb E\det(U^*U)$ equals $W$. Indeed the column wedge of $U$ lives on at most two sites, so every alternating pair has exactly one alternating physical site among them. Averaging over the remaining paired indices gives the symmetric projections on $J$. Also
$$
                6^k\mathbb E\,m\|X\|_F^2\ge 5^{-k} aD .
$$
Here the left side is $(6/10)^k$ times the squared tensor coefficient norm of the products of the entries of $U$ and $X$. A product of forms of degrees one and two has squared coefficient norm at least $1/3$ of the product of squared norms for each shared variable. More generally the lower factor for degrees $d,e$ is $\binom{d+e}d^{-1}$. Expand the symmetrizers against the unsymmetrized product. The within-group permutations give that fraction and every other contribution, after removing within-group permutations, is a trace of the product of two positive reduced matrices on the interchanged slots. Sum over component pairs for tensor outputs. The upper factor is one by orthogonal projection. This proves the two bounds on $D$ used in (1).

## 3. From a determinant error to agreement on the selected sites

For $j\in J$ and rows $s,t$, consider the antisymmetric difference
$$
        A_s\otimes G_t-G_t\otimes A_s
$$
on two copies of $J,Q$. Symmetrize each selected site other than $j$ across the copies, leaving $j,Q$ free. Let $L_j$ be the sum of squared norms of the resulting tensors over $s,t$. We claim
$$
                      w_j(A)L_j\le 2\cdot6^k a^2 D.                \tag{5}
$$

To verify this, contract the spectators of $A,G$ against independent covectors $x,y$ on the full spectator space. Contract the selected sites other than $j$ against common covectors $z$. Write $M,N$ for the resulting three-by-two matrices. They include the column label. Then $M\otimes N-N\otimes M$ has squared coefficient norm $L_j$. Let $P$ be the coefficient vector, in a further covector $v$, of
$\det(v^T M,v^T N)$. Thus $\|P\|_c^2=D$ with all variables included. Pointwise in $x,y,z$ one has
$$
  \|\wedge^2 M\|^2\|M\otimes N-N\otimes M\|^2
                          \le 4\|M\|_F^4\|P\|^2 .                  \tag{6}
$$
In fact use common unitary row and column changes so the only nonzero entries of $M$ are $u,v_0\ge0$ in positions 11 and 22. For rows $(c,d),(e,f),(g,h)$ of $N$,
$$
 \begin{split}
 \|P\|^2&= u^2|d|^2+v_0^2|e|^2+
            (|uf-v_0c|^2+u^2|h|^2+v_0^2|g|^2)/2,\\
 \tfrac12\|M\otimes N-N\otimes M\|^2
       &=(u^2+v_0^2)(|d|^2+|e|^2+|g|^2+|h|^2)+|uf-v_0c|^2 .
 \end{split}
$$
Comparing coefficients and using $\|\wedge^2 M\|^2=u^2 v_0^2$ gives (6).

Integrate (6) in the Gaussian coefficient metric. On the left the product has degree pairs $(2,2)$ at $k-1$ variables and $(2,1)$ in $x$. The lower product factor is $1/(3\cdot6^{k-1})$. The squared coefficient norm of $\wedge^2 M$ is at least $w_j(A)$, since the full spectator symmetric square contains the product of the individual symmetric squares. On the right the upper product bound gives $4a^2 D$. This is (5). If $K$ is empty one can still use scalar $x,y$.

Finally, each two-vector difference is a multiple of a normalized wedge on $k+1$ sites of dimensions at most three. The projection defining $L_j$ keeps exactly the singleton alternating patterns at $j$ and $Q$, since the total pattern is odd. Summing over $j$ keeps every singleton at least once. The sum of the unprojected squared norms is $2\eta$, so [single-swap.md](single-swap.md) gives
$$
                         2 c_{k+1}\eta\le\sum_{j\in J} L_j.
$$
Together with (5) and Section 2 this proves (1).

## 4. Checks

Use Python with NumPy and assertions enabled. Run check_alignment.py with the companion modules listed at its top. The controls test the pointwise inequality, the projection formulas including the extra-row coefficient, and (1)–(5) on complex arrays. Numerical checks are separate from the proof.
