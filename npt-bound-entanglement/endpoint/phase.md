# A phase inequality for individual Werner witnesses

28 December 2026. A necessary test at every copy count, motivated by the four-copy stationary search. It uses no positivity assumption on lower copies.

## 1. Scalars and test

Take any $C=AB^*$, with two columns in each factor, on $n$ finite-dimensional sites. Write $T=B^*A,\ \tau=\operatorname{Tr}T=\operatorname{Tr}C$ and set
$$
 \begin{aligned}
   L&=|\tau|^2, & M&=\|T-\tfrac12\tau I_2\|_F^2,\\
   u&=\tau^2, & v&=\operatorname{Tr}(C^2)-\tfrac12\tau^2,\\
   z&=\sum_{J\subseteq[n]}(-1/2)^{|J|}
                 \operatorname{Tr}[(\operatorname{Tr}_J C)^2].
 \end{aligned}
$$
Here $z=b_n(C^*,C)$ uses a bilinear trace, whereas $q_n(C)=b_n(C,C)$ uses squared norms. For a factorization with $\|A\|_F=\|B\|_F=1$, these are ordinary two-replica scalars or combinations thereof. For instance $\|T\|_F^2=\operatorname{Tr}(AA^*BB^*)$. Define the real fourth moments
$$
 R=|z|^2,\qquad f=\operatorname{Re}(\bar z u),\qquad
 g=\operatorname{Re}(\bar z v),\qquad k=\operatorname{Re}(\bar u v).
$$
Each of $R,f,g,k,LM$ is unchanged on conjugating by local unitaries, permuting sites, exchanging $A,B$, or conjugating their entries. Thus each is **linear in the symmetrized four-replica moments**. This remains true when using unnormalized $A,B$ since the five polynomials have identical degrees.

**Theorem.** For each individual matrix,
$$
 \boxed{\qquad |k|\le LM,\qquad |2fg-Rk|\le R LM. \qquad}          \tag{1}
$$
In fact one may use any common complex scalar $z$ in the definitions. The chosen $z$ makes the quantities vanish on the spin families.

To prove it, $v=\operatorname{Tr}[(T-\tau I_2/2)^2]$ gives $|v|\le M$ by Cauchy–Schwarz and $|u|=L$. The exact identity
$$
                   2fg-Rk=\operatorname{Re}(\bar z^{\,2}uv)
$$
gives both bounds. Equality can occur with $RLM>0$, for example on the projector onto a unit product vector with a zero second column. This proof applies without restriction on $n$, on the dimensions, or on the singular values.

The sharper phase information behind (1) is that the real Gram matrix of $(z,u,v)$ has rank at most two. More generally for
$$
 h_j=\binom nj^{-1}\sum_{|I|=j}\operatorname{Tr}[(\operatorname{Tr}_{I^c} C)^2],
 \qquad j=0,\ldots,n ,
$$
the real Gram matrix $G=\operatorname{Re}(h h^*)$ has rank at most two, even after the symmetries above. Here $u=h_0,\ v=h_n-h_0/2$, and $z=\sum_j \binom nj(-1/2)^{n-j}h_j$. The rank and the second constraint in (1) need not survive taking mixtures of inequivalent physical inputs. They can therefore reject points in a convex moment relaxation of the one-matrix problem.

## 2. Vanishing and derivatives on spin wedges

Take a spin wedge as in [spin-neighborhood.md](spin-neighborhood.md). In the matched qubit coordinates on $m\ge1$ active sites we may take
$$
 A=P\otimes s,\qquad B=J\bar P E^T\otimes t,\quad
 E=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad J=E^{\otimes m}.
$$
In $T=\langle t,s\rangle E P^T J^T P$, the matrix after $E$ is symmetric for $m$ even and skew for $m$ odd. Hence
$$
 m\ {\rm even}\ \Longrightarrow\ L=0,\qquad
 m\ {\rm odd}\ \Longrightarrow\ T=\tfrac12\tau I_2,\ M=0.
$$
Other full-rank factorizations act by similarity on $T$ and preserve these zero conclusions.

Also $z=0$. On the active space the compression of the Werner tensor is the product of orthogonal projections onto the traceless qubit matrices. It kills the active part $P E P^T J^T$ of $C$. Indeed right multiplication by $J$ intertwines the product projection with the tensor product of symmetric projections, which annihilates the globally skew tensor $P E P^T$. Both $C$ and $C^*$ are supported on those same qubits there. Thus $R,f,g,k,LM$ vanish, and they vanish on any average of spin wedges.

For even total $n$ another vanishing product is $L\mathcal E$, where
$$
 \mathcal E=\tfrac12\sum_{X=A,B}
     \langle x x|\prod_{i=1}^n(I-F_i)|x x\rangle,\qquad x=\operatorname{vec}X .
$$
Here $F_i$ swaps just physical site $i$. In the odd-active case there are an odd number of spectator sites. Projecting two copies of their common vector onto local alternating spaces gives zero by the total exchange sign. This holds separately for each frame.

If symmetrized **physical** moments have expansion $x(s)=x_0+s d+o(s)$ at an individual spin wedge, $s\downarrow0$, the derivative data obey (1) with all five fourth moments evaluated at $d$, by homogeneity and continuity. In addition $f(d)=0$ in the even case and $g(d)=0$ in the odd case. For example $L=O(s)$ in the even case and $|f|\le\sqrt R L=O(s^{3/2})$. The odd case uses $|g|\le\sqrt R M$. Here frames have fixed unit norms so $L,M$ are linear lower moments. At any mixture of spins the homogeneous test (1) on $d$ still follows if $x(s)$ is physical, without choosing a parity. The same test applies directly to $d=y-x_0$ for any single physical input $y$ and any spin mixture $x_0$, even without a small parameter.

## 3. Checks

Run the independent check in this directory with Python and NumPy.

    python -B check_phase.py

The code uses Gaussian-integer inputs, checks the complex identity by integer products, and evaluates $2^n z$ by partial traces. Among 350 general tests at one through five qutrits, 14 real controls attained the nonzero bound. There were 105 further spin checks, including bases without the isometry normalization. See check_phase.log. For exactness of the small linear operations in binary64, each entry of each frame has modulus at most 2. Each matrix product entry has modulus at most 8. In the partial-trace calculation, each trace product sum before the coefficient has sum of absolute values at most $64\cdot 3^{2n}$, and the total with coefficients at most $64\cdot 3^{3n}$ for $n\le5$. The small two-by-two contractions also stay below $2^{53}$. Final dot products of integer pairs use arbitrary precision.

Passing this test does not establish that a set of moments comes from one matrix. The unrestricted four-copy endpoint remains open.
