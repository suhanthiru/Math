# How much can four identical AdamW responses tell us?

A single coordinate of AdamW can give the same normalized response even as the gradients change. Suppose we know the pattern of three successive gradients up to a common positive multiplier. If the pattern is nonconstant and the second moment retains some history, four identical responses leave at most four possible multipliers. With only three observations, an example below admits every positive multiplier.

This calculation isolates one step in studying whether a neural network can settle into a fixed state. It treats a scalar recurrence without bias correction. It does not establish convergence or neural collapse.

Let $m_j$ be the first moment and $s_j$ the square root of the second moment. Fix $0\le\beta,\tau<1$ and $\epsilon>0$. Let $F_j$ be the signed gradient input. The first observation includes its own update. For $j=0,1,2,3$ require the same response $c_*$, with the moments updated after phase zero.

$$
   m_j=c_*(\epsilon+s_j),\qquad s_j\ge0,\qquad
   m_j=\beta m_{j-1}+(1-\beta)F_j,\quad
   s_j^2=\tau s_{j-1}^2+(1-\tau)F_j^2\quad (j=1,2,3),
\tag{138.2}
$$
where $c_*$ is the common response. The initial root $s_0$ is arbitrary. No choice of $F_0$ is required.

## A scale test using the three new forces

**Lemma.** Fix $g\in\mathbb R^3$ and scale $F_j=r g_j$, $r>0$. If $\tau>0$ and g is nonconstant, (138.2) permits **at most four** different positive r, allowing both $c_*$ and $s_0$ to vary. If $\tau=0$ and $g_2\ne g_3$, it permits at most one.

*Proof.* A nonzero force implies $c_*\ne0$. Write $u=1/c_*$, $w=s_0/r$, $e=\epsilon/r$ and $S_j=s_j/r$. Thus $S_0=w$ and
$$
 S_j^2=\tau S_{j-1}^2+(1-\tau)g_j^2,\qquad
      g_j u=e+T_j,\qquad T_j=\frac{S_j-\beta S_{j-1}}{1-\beta}.
\tag{138.3}
$$
If $\tau=0$, the values $T_2,T_3$ use $S_j=|g_j|$ for $j\ge1$. Two distinct forces determine u and e, and $e>0$ determines r. On each orthant use the corresponding signed expression for the absolute value.

Suppose $0<\tau<1$ and put $\gamma=\sqrt\tau$. For any zero $g_j$, (138.3) implies
$$
     (\beta-\gamma)S_{j-1}=(1-\beta)e>0.
\tag{138.4}
$$
In particular $\beta>\gamma$ then, and consecutive zeros are impossible because $S_j=\gamma S_{j-1}$ at the first zero. With just one nonzero force it must be the middle one. Equation (138.4) gives $S_0=S_2$, or $w^2=g_2^2/(1+\tau)$, and then a unique e.

It remains to consider three nonzero entries or exactly one zero. Choose the nonzero vector
$$
            l=(g_2-g_3,g_3-g_1,g_1-g_2)^\top .
$$
It is perpendicular to g and to the constant vector. Hence $l^\top T=0$. Let B be the $3\times4$ map $(BS)_j=S_j-\beta S_{j-1}$. Put
$$
    y=w^2,\qquad d_0=0,\qquad
    d_j=(1-\tau)\sum_{i=1}^j \tau^{-i}g_i^2,\qquad
    S_j=\gamma^j\sqrt{y+d_j}.
\tag{138.5}
$$
After grouping coincident shifts, the equation $l^\top B S=0$ has the form
$$
                       \sum_{\nu=1}^{p} a_\nu\sqrt{y+b_\nu}=0,
\tag{138.6}
$$
with distinct nonnegative shifts $b_\nu$ and $p\le4$, discarding terms with zero coefficient.

There is at least one remaining term. If every $g_i$ is nonzero, the four shifts are distinct and $B^\top l\ne0$ by the full row rank. If just $g_j$ vanishes then there are three distinct shifts. The space of vectors in (138.5) with independent placeholders for the three radicals is exactly the three-dimensional subspace $S_j=\gamma S_{j-1}$. The kernel of B is spanned by $(1,\beta,\beta^2,\beta^3)^\top$. By (138.4) this vector does not belong to the subspace. Thus B maps that subspace onto $\mathbb R^3$ and the nonzero l cannot annihilate it.

For completeness distinct shifts give linearly independent functions on $y>0$. If a combination vanished identically, expand at infinity after dividing by $\sqrt y$. The first p binomial coefficients of exponent $1/2$ are nonzero. The resulting equations $\sum_\nu a_\nu b_\nu^j=0$ for $0\le j<p$ are an invertible Vandermonde system. This applies to every signed combination of the retained terms. For $p\ge2$ form the product of all $2^{p-1}$ signed combinations with first sign fixed positive. It is invariant under reversing the sign of any radical, including the first by reversing every other sign and taking the even number of minus signs outside. Thus it is a polynomial in y of degree at most $2^{p-2}\le4$. No factor vanishes identically, so the polynomial is nonzero. Every solution of (138.6) is a root, including at y zero by continuity. For $p=1$ square the single term directly.

For each candidate y take $w=\sqrt y\ge0$. Two distinct $g_i$ determine u and e in (138.3). A positive e fixes $r=\epsilon/e$. This proves the counting bound.

## Three scalar observations leave room for a continuous range of scales

Take $\epsilon=1,\beta=.9,\tau=.25$. For every $w>0$, take $g_1=0,g_2=1$ and
$$
 S_0=w,\quad S_1=w/2,\quad S_2=\sqrt{w^2/16+3/4},\quad
 e=4w,\quad u=10S_2-w/2>0 .
$$
Then (138.3) holds through phase 2. With $r=1/e$ the common response is $1/u$ for all three observed states and the second force has size r. The scale can be any positive number. In particular one cannot simply repeat the coordinate-scale argument with three observations. This scalar example allows an initial history and does not show that four is the best possible network bound.

At four observations a **nonconstant** force can still occur at an isolated scale. Put $\beta=.9,\tau=9/16,\epsilon=1$ and take actual forces $0,5/6,0$ in phases 1 to 3. With roots $2/3,1/2,2/3,1/2$ starting at phase 0 the common response $5/19$ gives $m_j=(5/19)(1+s_j)$ and satisfies both recurrences exactly.

[The rational checker](batch_rate_check.py) verifies these examples, including twelve instances of the three-observation family and the two periodic examples. It tests the elimination on all $125$ triples in $\{-2,-1,0,1,2\}^3$ for 22 positive second-rate settings paired with first rates that include zero, $\tau$ and $\sqrt\tau$. The 2,750 tests comprise 110 constant triples, 904 ruled out by zero positions and 1,736 with nonzero elimination polynomial, of which 632 retain all four radicals. In 32 cases only the middle force is nonzero and the same elimination also works. The checker groups equal shifts before taking the signed product. With A, B, C, D the **squares** of the four retained terms, that product is
$$
            \big((A+B-C-D)^2-4AB-4CD\big)^2-64ABCD.
$$
Evaluating at five rational arguments suffices to exclude the zero polynomial. Run `python batch_rate_check.py`. See [the exact scalar examples](logs/batch_scalar.csv) and [the shape check](logs/batch_shapes.csv). The examples use the state at phase zero after its observation, so its preceding force is unspecified.

