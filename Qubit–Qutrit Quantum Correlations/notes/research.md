# Research log

The sign is quantum minus measured, and all calculations use nats.
The proof drafts are in manuscript/. The following notes track work still being checked.

## Bibliographic checks

The requested baseline is v4 of Zhang--Qian (https://arxiv.org/html/2608.14806v4).
Earlier https://arxiv.org/html/2608.14806v2 explicitly posed the product-anchor
second variation ACC as Definition 7.2 and Sec. 11. Its v2 example has
quantum MI 0.028428495818367566714 and measured MIs 0.017468213498549782652,
0.011177265400729033911. The rational Gram factor specified in v4 was
not listed in the arXiv v2, v3, v4 sources. Archive SHA256:
v2 76B8D3D55646D60EBFE1E1EA1506E4EEEAE2ACA3C92386FD131CEA0A2B7AF447
v3 D22FE9D1664EB4840D7B80D486FB78E432395F6D18C28E101E0630A3857424DF
v4 FE2C7854C6AA472552FAB6615E0915E37A312930EF0C1290B004D30E054C1723
The unrefereed anonymous Evidence Press manuscript (https://doi.org/10.5281/zenodo.23933731)
reports a sharp qutrit triangular discrimination 8/3 and every-pair violations
for 2 by n, n>=4. Do not claim those results or assume its certificate.
See https://evidencepress.org/releases/qutrit-complementary-discrimination/
for the compression and the angle threshold 1/2.
WWC arXiv:2608.04916v1 eqs 2,11,12. SBH PRA 90 062119 (2014).
Iqbal DOI 10.1007/s11128-026-05258-2 Prop 3. Dobrushin coefficient via
hinges, cite Polyanskiy--Wu arxiv:1508.06025.
No matching theorem turned up for arbitrary product rays, arbitrary
Bob-classical states, the qutrit covariance or the full ACC test in searches
through 15 Dec 2026. This is a bounded literature check.

## Verified product-anchor proof

At sigma=alpha(x,y,z) tensor beta, define traceless-in-expectation D,F
diagonal in Bob Q,R. Use H=(Z-z)D+(X-x)F and c=1-z^2, d=1-x^2.
BKM dual of pinched chi-square Hessian can be tested by
<K_sigma H,H> <= c V_D + d V_F. Only four independent coordinates.
Yields ACC if proven for every D,F. Log mean <= (u+v+4sqrt(uv))/6
by series for sinh(t)/t <= (cosh t+2)/3, so enough to prove it
for 1/3 sym covariance plus 2/3 square-root covariance. Set a=sqrt(1-|r|²),
V_D=tr beta D², L_D=V_D-tr sqrt(beta) D sqrt(beta) D,
C+iM=tr beta D F and K=tr sqrt(beta) D sqrt(beta) F.
After multiplying variance deficit by 3(1+a)/2 it is
 (x²+y²)(V_D+a L_D)+(z²+y²)(V_F+a L_F)+a²(1+a)(L_D+L_F)
 +xz[(1+a)C+2a K]+(1+a)y M.
For a<=1/3 use |C+iM|<=sqrt(V_D V_F), |K|<=sqrt(V_D V_F),
(1+a) sqrt(x²z²+y²)+2a |xz| <=2 sqrt(x²z²+(1-a²)y²).
For a>=1/3 use one qutrit covariance certificate
 |C+K| <= sqrt[(V_D+2 L_D)(V_F+2 L_F)].
It suffices at a=1 (allow larger a-independent L). Interpolate the
bound at 1/3 with a=1 linearly for the quadratic form in xD,zF, so
 |xz[(1+a)C+2aK]| <= x²(V_D+lambda L_D)+z²(V_F+lambda L_F),
lambda=3a-1. Remaining y terms suffice since |M|<=sqrt(2 L_D V_F)
and its transpose by Cauchy on [sqrt beta,D]. Put
p_D=a²(1+a)+(a-lambda)x²+a y², p_F similarly with z. Need
sqrt(2p_D)+sqrt(2p_F)>=1+a, by AM-GM twice.
Minimum over x²,y²,z² at an x or z vertex (concavity). Enough
a-lambda(1-a)>=9(1-a)^2/16 since sqrt((1+a)/2)<=(3+a)/4.
Check 16a-16(3a-1)(1-a)-9(1-a)^2 =39a²-30a+7>0.
Strictness for both biases nonzero on support gives an actual uniform
neighborhood via an explicit norm radius from the generalized spectrum.
For the rational Gram use native D, F features: S Hermitian 9 real coordinates
diag, real offdiag, imag offdiag i*sqrt(3). A feature for each pair of S
coordinates k<=l and each independent difference of d in union of supports.
60 features for Q, same for Fourier rotated S, f. Gram for V+2L costs
and - (C+K) obtained numerically by src/sos_cov.py, src/cov_opt.py.
src/rationalize.py obtained the sharp coefficient 2. Both independent
exact verifiers passed on inputs/covariance_sharp.json. Rank 111. The
nine null vectors are the linear terms in the sharpness construction
as (q,r) range over the nine ordered pairs. This gives a fast check of
rank and semidefiniteness using only integer arithmetic for acceptance.
The earlier full-rank certificate at 5/2 is obsolete.

## Two arbitrary mixed product terms

manuscript/line.tex supersedes the two-ray proof (retained as an
independent proof for pure factors). Any correlation tensor of rank
one is a qubit affine line. Bob's binary-test curve is the positive
part trace of W-t beta. Its distribution nu dominates the measured laws.
For each t, the two Jensen kernels divided by the full kernel lie in
[0,1] and have sum at most sqrt(8/3), because reducing the positive
part of a matrix of nonnegative trace to make it traceless leaves the
negative mass unchanged. The qubit exclusion lemma applies pointwise.
The main entropy step is S(A|B) <= E_nu S(tau(u)), for arbitrary finite
Bob. Proof via log determinant, spectral layer integration, the beta
integral and Araki--Lieb--Thirring is in line.tex. Relevant comparisons
are arXiv:2208.12194 and arXiv:2306.12343. No exact match found in the
search of 15 December. src/line_tests.py ran 600 numerical challenges.
The qutrit bounds held up to integration/rounding error.

## Further searches and controls

Public DataCite and Zenodo search endpoints queried 15 Dec 2026 for
the quoted phrase "complementary quantum correlations". The former
listed the arXiv item, Evidence Press and the separate qutrit
certificate (among others), the latter the two unrelated releases.
No author Gram input. GitHub repository search returned the independent
AlperTheKing project. Also checked the topical open problem at
https://openquantumproblems.com/np/PN5 which reports status as of
November, prior to v4. The authors were not contacted.

All four stored multistart factors in inputs/factors.json were replayed
with zero deviation of the output densities. Interval enclosures via
src/interval_gram.py at 256 and 384 bits certify the positive gaps of
the exact finite decimal inputs, even on the apparent negative run.
The second set of four inputs is reconstructed by spectral factors.
Its independent mpmath and Acb checks agree.

## Approaches beyond the proven cases

* The crossed-pinchings estimate alone fails in both directions on
  the plane example (see manuscript). A rate claim for dephasing Bob
  also fails. For example mix |+,r0> and |-,(r1+r2)/sqrt(2)> equally
  in the X/R bases. The gap starts at zero. Removing Bob's Q coherences
  partially creates a strictly positive gap as the R readout loses
  information that the coherent measurement on the second subspace can
  still recover. src/flow.py. Both examples are obstructions only.
* For Alice-only dephasing around Z and X at equal rates, the quantum
  dissipation involves half the sum D(rho||P rho P), P=Z,X. The
  scalar integrand for each registered qubit bias x is
  x^2/(1-t^2 x^2), 0<=t<1. Requiring the differential comparison for
  each t is too strong already on classical Bob. Take two equiprobable
  Q labels with qubit (x,z)=(3/25,7/10),(2/25,4/5). For t=9/10 the
  endpoint average minus the midpoint value of
  s/(1-t^2 s)-z^2/(1-t^2 z^2), s=x^2+z^2, is negative. This need not
  rule out the integrated estimate. src/spin.py, src/fisher.py,
  src/tilt_tests.py. Tilt c=-1/3 is attained on a qutrit plane.
* The normalized trace-exponential criterion in src/dual.py is
  equivalent by Gibbs duality to the desired full theorem. Experiments
  src/cycle.py, src/split.py and src/sandwich.py test possible upper
  bounds, not CQC states. The elementary Golden--Thompson split
  at index 1 and one of the split upper bounds fail.
* Lean 4.24 now checks scalar_log_bounds directly for the logarithmic
  T, including differentiation, without any tail hypotheses.
