# A determinant on the orthogonal plane and an exchange bound at a Werner zero

28 December 2026. Analytic necessary conditions. The general determinant test uses positivity one copy lower. The exchange bound uses the critical equations as well. Both apply in particular to the four-qutrit first-zero problem.

## 1. Statement

Use the notation of [stationary-slices.md](stationary-slices.md). At a distinguished qutrit let $Q_{ij,kl}=b_{n-1,t}(C_{ij},C_{kl})$ and let $R=Q^\Gamma$ transpose the second qutrit index. Suppose that
$$
  h(x,y)=\langle x\otimes y,R(x\otimes y)\rangle
   =y^*K(x)y=q_{n-1,t}\Big(\sum x_i\bar y_j C_{ij}\Big)\ \ge0 .
$$
This holds for rank two given the lower-copy theorem at $t$. In this note $x$ is uniform on the complex unit sphere in dimension three, $P_x=I-xx^*$, and $K_\perp(x)$ is the two-dimensional compression of $K(x)$ to $x^\perp$.

Set
$$
\begin{aligned}
 D&=12\,\mathbb E[(\operatorname{Tr}K(x))^2-\operatorname{Tr}(K(x)^2)],\\
 L&=60\,\mathbb E[(\operatorname{Tr}K(x))x^*K(x)x-x^*K(x)^2x],\\
 D_\perp&=120\,\mathbb E\det K_\perp(x).
\end{aligned}
$$
Both $L$ and $D_\perp$ are nonnegative, by the spectral theorem and $K(x)\succeq0$. Expanding in a basis starting with $x$, the expression for $L/60$ averages the two principal minors containing that first direction. The third minor is the determinant in $D_\perp$. Thus
$$
                 D_\perp=5D-2L,\qquad 0\le L\le 5D/2.              \tag{1}
$$
In particular $D$ equals the Gaussian quantity in [slice-kernels.md](slice-kernels.md).

**Orthogonal-plane estimate.** There exists a unit $x$ and a scalar $\lambda\ge0$ such that
$$
 K_\perp(x)=\lambda I_{x^\perp},\qquad
              \lambda^2\le 3D_\perp/20.                           \tag{2}
$$
For four copies at $t=1/2$, a single $D_\perp=0$ at any site implies $q_4(C)\ge0$, with every nonzero zero a spin wedge. Indeed (2) gives two independent null vectors of $K(x)$ by positivity, and [two-row.md, Corollary 2](two-row.md) applies. For rank one the nonzero value is positive. The same conclusion follows from $L=0$. In this case at any chosen $x$, either $h(x,x)=0$, giving the aligned criterion, or the two other diagonal entries equal the corresponding squared off-diagonal moduli divided by $h(x,x)$. The PSD Schur complement then has zero diagonal and vanishes, giving nullity at least two again. Both $L,D_\perp$ vanish on spin wedges by (1) and $D=0$ there.

**Stationary exchange estimate.** Assume in addition that for $s=1/t-2\ge0$,
$$
 \mu=\operatorname{Tr}_2Q=(\operatorname{Tr}_1Q)^T,\qquad
 Q\Omega=(2+s)\operatorname{vec}\mu,\qquad \Omega=\operatorname{vec}I_3 .
$$
Put $S=\operatorname{Tr}Q,\ P=S^2-2\operatorname{Tr}(\mu^2)$, and $P_\pm=(I\pm F)/2$ where $F$ swaps the qutrits. Use $V=P_+ R P_-$, which measures the failure of $R$ to commute with the exchange. The following identity and bounds hold.
$$
 \boxed{\quad D_\perp=D-(1-s^2)P-4\|V\|_F^2,\qquad
 (1-s^2)P+4\|V\|_F^2\ \le D\le 2P-2\|V\|_F^2-\tfrac3{11}sS^2.\quad} \tag{3}
$$
In particular $6\|V\|_F^2\le(1+s^2)P-3sS^2/11$. At the endpoint the upper bound in (3) is $5P-3D+D_\perp\ge0$ after eliminating $V$. These inequalities are linear in fourth moments.

## 2. Proof of (2)

If the two eigenvalues of $K_\perp(x)$ were distinct for every $x$, its least eigenline would give a continuous map $\mathbb{CP}^2\to\mathbb{CP}^2$ with image at $[x]$ perpendicular to $x$. The map is well defined because $K(x)$ is phase independent and a simple eigenline in a continuous field of two-planes varies continuously. It cannot have a fixed point. But the induced action on degree two rational cohomology is multiplication by a scalar $d$, and the cohomology ring is $\mathbb Q[u]/(u^3)$, with $\deg u=2$. The Lefschetz number $1+d+d^2$ is positive. This contradicts the [Lefschetz fixed point theorem](https://www.math.harvard.edu/media/qf15sol.pdf#page=5).

For a unit $x$, $\det K_\perp(x)=x^*\operatorname{adj}K(x)x$ is the restriction of a nonnegative polynomial of bidegree $(3,3)$. For any fixed unit $x_0$, average this polynomial on the sphere at fixed $u=|x_0^*x|^2$. The result is a nonnegative polynomial $p(u)$ of degree at most three. Indeed average the phase in $x=\sqrt{u}\,e^{i\theta}x_0+\sqrt{1-u}\,y$, with $y$ uniform in the orthogonal unit sphere. Only matching powers of the first component remain. The density of $u$ is $2(1-u)$, for example by normalizing three independent complex Gaussians. The identity
$$
  \int_0^1 2(1-u)p(u)\,du
     =\tfrac14 p(0)+\tfrac{25}{36}p(2/5)+\tfrac1{18}p(1)
$$
follows by testing the first four powers. Therefore at every $x_0$ the determinant is at most $18D_\perp/120$. Apply this at the double eigenvalue.

## 3. Exchange decomposition and proof of (3)

Let $U=P_+ R P_+$, $A=P_-R P_-$, so $R=U+A+V+V^*$. The stationary equations imply
$$
 \operatorname{Tr}_2 R=\operatorname{Tr}_2(FRF)=\mu,\quad
 \operatorname{Tr}_2(RF)=\operatorname{Tr}_2(FR)=(2+s)\mu .
$$
For the mixed contraction, the $ik$ entry of $\operatorname{Tr}_2(RF)$ is $\sum_j Q_{ik,jj}$. Thus
$$
  \operatorname{Tr}_2U=(3+s)\mu/2,\qquad
  \operatorname{Tr}_2 A=-(1+s)\mu/2,\qquad
  \operatorname{Tr}_2 V=0 .                                      \tag{4}
$$
Let $W:\mathbb C^3\to\bigwedge^2\mathbb C^3$ have columns $(|jk\rangle-|kj\rangle)/\sqrt2$ in cyclic order. Direct contraction gives
$\operatorname{Tr}_2(W H W^*)=(\operatorname{Tr}H\,I-H^T)/2$.
The map on the right is invertible. Writing $h=\operatorname{Tr}\mu^2$, we obtain
$$
     W^* A W=-(1+s)(S I/2-\mu^T),\quad
     \|A\|_F^2=(1+s)^2(h-S^2/4).
$$
The two marginal norms in the Gaussian expression for $D$ cancel, giving
$$
        D=S^2-\|U\|_F^2-(1+s)^2(h-S^2/4)-2\|V\|_F^2.              \tag{5}
$$

To compute $L$, use a standard complex Gaussian $x$ in place of the unit vector, canceling the factor $60=3\cdot4\cdot5$ by the sixth radial moment. Now
$$
 \operatorname{Tr}K(x)=x^*\mu x,\qquad
 x^*K(x)x=\langle xx,U(xx)\rangle,\qquad
 K(x)x=(x^*\otimes I)(U+V^*) (xx).
$$
In the expectation of the product of the first two quantities the two pairings internal to $x^*\mu x$ and the remaining tensor give $2S\operatorname{Tr}U$, and the other four give $4\operatorname{Tr}(\mu\operatorname{Tr}_2U)$.
For the squared norm of the third expression set $B=U+V^*$, symmetric on its two input indices. In
$\sum_j |\sum_{i,k,l}\bar x_i B_{ij,kl}x_k x_l|^2$
the two pairings connecting the singled-out indices across the square give $2\|B\|_F^2$. The other four each contract one input against the first output on both sides and give $4\|\operatorname{Tr}_1 B\|_F^2$ in total. The latter partial trace is $(3+s)\mu/2$ by (4), since $FUF=U,\ FV^*F=-V^*$. Hence
$$
             L=(3+s)(S^2-(1+s)h)-2\|U\|_F^2-2\|V\|_F^2 .         \tag{6}
$$
Substitution into (1) proves the identity in (3).

For the upper bound apply [stationary-slices.md, Eq. (3)](stationary-slices.md) to the matrix whose partial transpose is $(R+FRF)/2=U+A$. This matrix is block positive since swapping the arguments preserves the two product-vector inequalities. It satisfies the same stationary equations by (4), with identical $S,\mu,P$. The earlier proof uses only these assumptions. Its $D$ is $D+2\|V\|_F^2$ by (5), proving the upper bound.

## 4. Four-replica rows and replay

For slots ordered $a,a,b,b$ take the local operator at the distinguished site to be
$$
 T_D=(I+F_{01})(I-F_{23}),\qquad
 T_L=\Big(\sum_{\pi\in S_{\{0,1,2\}}} V_\pi\Big)(I-F_{23})
$$
for $D,L$ respectively. The other physical sites carry $(I-tF_{02})(I-tF_{13})$, and the auxiliary qubit carries $F_{02}F_{13}$. These follow by the Gaussian second and third tensor moments of $xx^*$ after contracting two copies of $R$ on pairs 02 and 13. In the second case the third $xx^*$ contracts one output in the expression for $L$. One may take the Hermitian part in that row. Use $5T_D-2T_L$ for $D_\perp$.

    python -B check_planes.py
    python -B check_split.py

Use NumPy and the two earlier check modules in the same folder. check_planes.py verifies the three determinant quantities on 48 physical inputs by direct Gaussian moments. In each component the weights at 0, the four fourth roots of unity and twice those roots are 12, 8 per root and 1 per doubled root, divided by 48. They reproduce the moments through bidegree $(3,3)$. The code compares the $9^3$ node sum with direct permutation contractions. The scaled three-copy $Q$ is Gaussian integral as in [slice-kernels.md](slice-kernels.md). The code checks a component bound of $2^{20}$ for the sum of the real and imaginary maxima, so even 81 products per permutation and the small permutation sums stay below $2^{53}$. All final products involving large weighted moments use Python integers. check_split.py checks 126 rational substitutions and exercises the norm identities at 360 synthetic stationary matrices and 128 physical spin inputs. Half the synthetic cases have positive definite $Q$, and the remaining half test the identities without imposing positivity.

These are necessary tests. The unrestricted four-copy endpoint remains open.
