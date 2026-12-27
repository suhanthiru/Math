# Calculation details and sensitivity checks

These are supporting calculations for [the note](note.pdf). The surface, null directions, generalized entropy prescription and mass convention are defined in §1 there. Reference numbers follow [the source audit](README.md). Published ingredients and deductions from the packet approximation are separated below.

## 1. Reproducing the published scaling

**Surface estimate used by [2].** The estimate is perturbative. In the near-horizon normalization of Appendix A, $\lambda\simeq e^{v/(2R)}$ and the classical outgoing expansion for coordinate offset $c$ scales like $c/(R\lambda)$. The negative Unruh flux makes the horizon area shrink. In (A.27)–(A.32) the area contribution to the expansion on the horizon is of order $-\ell_P^2/(R^2\lambda)$. The entropy derivative is modeled as $-\alpha$ times this term with $\alpha-1$ positive and of order one. The quantum marginal equation then balances

$$
\frac{c}{R\lambda}+(\alpha-1)\frac{\ell_P^2}{R^2\lambda}\sim 0.
$$

Thus $c$ is negative with magnitude of order $\ell_P^2/R$. A radial change of this size changes $4\pi r^2$ by order $\ell_P^2$. Order-one factors in the location are uncertain. This is the input to the frozen-ray estimate, not a calculation of the exact functional derivative on a singularity-ending sheet. The inward classical expansion is $-2/r$ for normal $-\partial_r$. The example assumes small inward entropy corrections. Neither the near-horizon argument nor spherical symmetry proves minimality against all competing surfaces in the physical Unruh state.

**Independent timing check.** For $r_i/R=1-d$, $d=\gamma/x^2$, and $r_{\rm end}/R=e<1-d$, the exact interval in the frozen metric is

$$
\frac{\Delta v}{R}=2[e-1+d+\ln(1-e)-\ln d].
$$

The first script also integrates $2(1-e^{-s})$ from $s=-\ln(1-e)$ to $s=-\ln d$ by Simpson's rule. This variable avoids rounding $1-d$ to one. Varying $\gamma$ from $1/2$ to $2$ and $e$ among $0,0.01,0.5$ checks a slope of 4 against $\ln x$ at large $x$. The fixed nonzero endpoints are diagnostics of travel time only. Their areas cannot simply be dropped in a generalized entropy computation.

**From timing to entropy.** If the effective packet spacing is $\beta R$ with $\beta=O(1)$ and a missing packet has mean entropy $s_*>0$ of order unity, the deficit estimate is $D\sim s_* \Delta v/(\beta R)$. Neither $s_*$ nor $\beta$ is fixed by the time interval. This rules out identifying 4 with the logarithmic entropy coefficient. At the level of [2, §5.1], the Hartle–Hawking state calibrates the local subtraction. The actual ingoing state is empty. Equation (5.8) provides a second accounting in terms of spacelike entropy when the contribution on the complementary piece and its mutual information can be neglected. Corrections from exact mode transmission, time dependence and null-surface renormalization are not estimated here.

**Endpoint caveat.** Ref. [2, p. 20] contemplates an endpoint of area $c_{\rm end}\ell_P^2$ with $1\ll c_{\rm end}\ll\ln x$. Small entropy from that area alone does not guarantee low curvature. For the static spherical metric with $f=1-R/r$, contraction in an orthonormal frame gives $R_{abcd}R^{abcd}=(f'')^2+4(f'/r)^2+4[(1-f)/r^2]^2=12R^2/r^6$, so sub-Planckian curvature requires $r/\ell_P\gg x^{1/3}$ up to constants. For example, at $x=10^6$ the invariant reaches one in Planck units at $r\simeq151.31\ell_P$, where $A/(4\ell_P^2)$ already exceeds $\ln x$ by a factor of about 5,206. The corresponding threshold area in Planck units grows faster than $\ln x$ as $x$ grows. This diagnostic uses the frozen interior. It identifies a limitation of using a tiny terminal sphere as a controlled regulator. The logarithmic reproduction follows the authors' formal endpoint prescription. It does not establish a uniformly small error for a physical cutoff. At fixed geometry a common terminal contribution can cancel in a difference of states.

## 2. Packet preparation and controls

**New calculation.** The reference is a member of the early-infall class, with two equally populated independent fields per pair. The state variation changes the covariance between fields, keeping every one-field state fixed. The normal-mode thermal states have no anomalous moments. A passive change of basis yields the number covariance matrix

$$
\begin{pmatrix}
\langle A^\dagger A\rangle & \langle A^\dagger B\rangle\\
\langle B^\dagger A\rangle & \langle B^\dagger B\rangle
\end{pmatrix}
=n\begin{pmatrix}1&\varepsilon\\\varepsilon&1\end{pmatrix}.
$$

The vanishing means and anomalous moments plus Gaussianity give thermal marginals. No phase-sensitive entanglement is required. The perturbation is small per pair when $|\varepsilon|\ll1$. With many copies, smallness of the total trace distance is not assumed. The effect on the mean stress is exactly zero in the free, additive theory. Stress fluctuations need not agree.

The pulse carries the same average energy $E=2Kn\hbar\omega$ in both preparations. In the narrow-band model, the variance of the total particle number is $K\sum_\pm t_\pm(1+t_\pm)$ because the passive rotation preserves the sum. Hence the relative rms energy is

$$
\frac{\sigma_E}{E}=\sqrt{\frac{1+n+n\varepsilon^2}{2Kn}} .
$$

At the tabulated parameters this is small for the integrated pulse. It does not bound local stress fluctuations. The wavelength scale $1/\omega=R/400$ is well above $\ell_P$ and shorter than the pulse width $R/4$. The total energy fraction is $1.6\times10^{-8}$. The pulse arrives while the sheet is regular. The mass term after subtracting the initial area is exactly $4\pi G(2ME+E^2)/\hbar$ within the assumed mass profile. The code uses its factored form to avoid subtracting two numbers of order $x^2$.

**Localization diagnostic.** Let $h(z)=\sqrt{630}\,z^2(1-z)^2$ on the unit interval and zero elsewhere. Then $\int h^2=1$, $\int |h'|^2=12$ and $\int |h''|^2=504$. For a carrier with phase $-\kappa(b-a)z$, Parseval's identity and the fourth-moment bound put at most $504/[\kappa(b-a)]^4=5.04\times10^{-6}$ of the envelope's ordinary squared Fourier norm across zero frequency. Relative rms bandwidth is $\sqrt{12}/100$. This bound is for a scalar signal. It does not estimate the entropy error on a sharply restricted QFT algebra, nor does it imply exact positive-frequency localization. Compact ray support and factorization are model assumptions.

**Independent numerical checks.** The first script sums binomially thinned geometric probabilities through occupation 119 for five transmission fractions and both normal modes at each tabulated correlation. It checks the normalization, mean and von Neumann entropy. The second script uses 65-digit decimal arithmetic for an independent 400-term geometric entropy sum at the central example. It then expands the normalized polynomials $(x+1)^i(x-1)^j$ through total occupation 52 to implement the field rotation. The coefficient of $x^k$ is multiplied by $\sqrt{\binom{i+j}{i}/[2^{i+j}\binom{i+j}{k}]}$. Tracing the other field gives a diagonal marginal by number conservation within each block. The discarded total probability is about $3.35\times10^{-14}$ and the reconstructed coherence is $0.19999999999924$.

## 3. Geometry and the all-enclosure estimate

Use the classical one-ended collapse extension up to the starting sphere, with the exterior slice specified on page 3. It can be continued inward through the regular portion of the collapsing geometry. Write $E_\sigma$ for the exterior on that slice and use the interior of its domain of dependence for the open wedge. Boundary conventions do not affect the ray count. The slope $s=dv/dr$ gives positive radial coefficient $s(2-fs)$ on the outer interpolation because $1\le s\le 1/f$ there.

**Stability at the starting cut.** At each pulse time the outgoing round congruence is an embedded sphere with radius bounded away from zero. Its generators are transverse to the incoming constant-$v$ congruence. The map from initial angular labels to angles at fixed $v$ is the identity. On this compact interval sufficiently small smooth $C^2$ changes of the starting surface keep the map a local diffeomorphism of degree one, hence a diffeomorphism. The surface stays a graph over the incoming ray labels there. There is a finite buffer in $v$ at the leading edge. The packet support therefore remains fully intercepted under both null variations. This argument assumes the regular collapse exterior has no other obstruction on the interval. The later high-curvature endpoint plays no role in counting these early rays.

**First exit.** For a compact smooth embedded separator $\nu$ on the exterior slice, take its exterior to be the side connected to the chosen end. A regular radial direction meets $\nu$ at finitely many points, with an outermost crossing. The critical values of the angular projection have zero solid angle by Sard's theorem. The area formula applied to the regular patches counts with multiplicity, so folds can only improve the bound. The exterior of $\nu$ is contained in the exterior of $\mu_Q$, implying nested domains of dependence.

For almost every direction outside the angular fraction $p$, an incoming pulse ray starts strictly in $E_\nu$. It crosses $L_{\mu_Q}$ transversely in the regular region. Just beyond that crossing it lies outside both wedges. Its first exit from the smaller open wedge is thus a boundary point, potentially on both boundaries. It cannot be in the chronological past of any interior point of the smaller wedge. Otherwise take an interior point just to the timelike past of the start and the supposed interior point to the timelike future of the exit. Their open causal diamond contains the exit and is inside the wedge by causal convexity, a contradiction. Equivalently, for points to the future of the slice one can extend any past-directed causal curve via the future point and apply the definition of the domain of dependence. Hence the first exit is on $L_\nu$ as defined in [2, Eq. (4.10)].

Ray labels $(v,\Omega)$ are counted once at first exit, even at coincident boundaries. This is an explicit partial-trace convention for the packet approximation. Smooth regular crossings suffice almost everywhere. Future Cauchy horizons are locally Lipschitz graphs by achronality, as discussed by [Beem and Królak](https://arxiv.org/abs/gr-qc/9709046). In charts at positive radius the projection onto ray labels is locally Lipschitz. Nondifferentiability sets of zero three-dimensional measure project to null sets. At smooth tangencies the projection has deficient rank, with image of measure zero by the area formula. The packet measure has a density in these labels.

**Numerical shapes.** In the inner part of the slice test $r/R=1+\rho(t)$ with $\rho(t)=c+dt$, $t=\cos\theta$, $0<c-d\le c+d<1$. The area and capture fractions are

$$
\frac{A_\nu}{4\pi R^2}=\frac12\int_{-1}^1(1+\rho)^2
 \sqrt{1+\frac{(2-f)d^2(1-t^2)}{(1+\rho)^2}}\,dt,
\qquad
\eta_\nu=\frac12\int_{-1}^1 [1-F(\rho)]\,dt .
$$

Here $f$ is evaluated on the graph with $u=\rho$. Rays on the exterior side cross by first exit. Those starting strictly inside have a past path missing the exterior, remaining outside the future development. Labels exactly on the graph have zero pulse measure. For $d>0$ the fraction $p$ is $(c+d-a)/(2d)$ clipped to the unit interval. The second script compares 2,048 and 4,096 Simpson subdivisions. At $(c,d)=(0.375,0.2)$ it finds $p=0.8125$, $\eta=0.5$ and fractional excess area $0.92686145$ above the lower estimate $0.45703125$. These tests illustrate the projection argument. They do not establish the result for other shapes by sampling.

## 4. What changes if the assumptions are weakened?

**Equal passive loss.** At transmission $q$ in each physical field the mutual information is

$$
I_q=K[2g(qn)-g(qt_+)-g(qt_-)].
$$

It is nonnegative by concavity and nondecreasing in $q$ by composing loss channels and using data processing. When the captured fraction is uniform over directions and the same rays are retained under nearby variations, the enclosure estimate generalizes to $\eta_\nu\ge q(1-p)$ and $S_\varepsilon(\eta_\nu)\ge(1-p)S_\varepsilon(q)$. The sensitivity table varies only this channel. It does not treat the backreaction of a reflected pulse. If the retained fraction changes under a displacement of the starting sphere, its derivative must be included in the quantum expansions.

**Conditional transfer to additional fields.** At a common regulator assume a product reference on the two complete field groups, separately fixed group marginals, unchanged uncorrelated spectators and additive stress tensors. Require each sheet restriction to factor into channels on the two groups. At the same geometry the counterterms cancel between preparations. On any such sheet $X$ the entropy difference is exactly $-I_X$. This statement extends to a regulator limit only if those differences and the required derivatives exist. For any enclosure the changed comparison margin equals

$$
\mathcal S_\varepsilon(\nu)-\mathcal S_\varepsilon(\mu_Q)
=\mathcal S_0(\nu)-\mathcal S_0(\mu_Q)+I_{L_{\mu_Q}}-I_{L_\nu}.
$$

By [5], complete recovery of the global mutual information at $L_{\mu_Q}$ is sufficient to preserve an existing minimum for all enclosures, including ones whose sheets are not nested. If the same bound holds under two-sided local cut variations, differentiability makes the first variation of the mutual information zero at this maximum. The later lightsheet sign is a separate question. With incomplete recovery the maximum possible decrease of the comparison margin is $I_{\rm global}-I_{L_{\mu_Q}}$. A small nonzero bound alone cannot protect a minimum against arbitrarily close competitors.

**Sensitivity to omitted entropy.** If $D_A=(A_\nu-A_{\mu_Q})/(4\ell_P^2)$ then $p\le D_A/C$, so the model margin is at least $(1-S_\varepsilon(1)/C)D_A$. A residual functional $B(\sigma)$ at unchanged geometry preserves the minimum whenever $B(\nu)-B(\mu_Q)\ge -(1-S_\varepsilon(1)/C)D_A$ for every enclosure. An absolute bound independent of separation is insufficient. No such uniform bound on the physical vacuum functional is claimed, and this estimate alone says nothing about the location of the marginal cut.
