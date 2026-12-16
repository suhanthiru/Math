# Addendum (12 December 2026): two more rigorous floors at kernels (14,14) and (14,18), and the end of our level-2 computations

Uchral Nyam-Osor (director of an AI-assisted research project), Ulaanbaatar, Mongolia. 12 December 2026.

This addendum is about the method, not about tau_5. Nothing here is a bound on tau_5. The bound tau_5 <= 43 is due to T. S. Tomar (preprint, https://doi.org/10.5281/zenodo.24093811). Version 1 of this record (NOTE.md and its files) is unchanged.

## 1. The program used here

The pointwise level-2 program pw(d1, d2) at kernel degrees (d1, d2) is the program of NOTE.md (n = 5, s = 1/2):

    pw(d1,d2) = inf F_(0,0)[1,1]
    subject to:  F_lam PSD for every lam,  <F, A^(1)> <= -1,
                 <F, A^(k)(S)> <= 0 for every admissible S with |S| = k in {2, 3, 4}.

Here the matrices A^(k)(S) are built by our own code, zkc.py (included), from the same zonal polynomial files as version 1 (zonalstore_5.tar.gz; all 1115 files byte-identical). zkc.py is our own implementation of that program. Its agreement with the package LasserreSphericalCodes rests on internal cross-checks and has not been independently reviewed, so the numbers below are about the program as defined by zkc.py. All numbers in this record are lower bounds (floors), so pw(14,14) >= 43.989 here and v(14,14) >= 44.195 in version 1 are not in conflict.

## 2. Theorem (rigorous)

| kernel (d1, d2) | pw(d1, d2) >= (rounded down) | certificate |
|---|---|---|
| (14, 14) | 43.9889346724 | s1414r_cert_h_r0.npz |
| (14, 18) | 43.2855471590 | s1418_cert_h_r0.npz |

Consequence: at kernel (14, 18) no level-2 certificate of this program, of any sum-of-squares degree, can prove tau_5 <= 42.

How the bound is proved. Each certificate gives finitely many admissible sets S and weights w_S >= 0. Put Z = E_(0,0) + sum_S w_S A(S). If Z is positive semidefinite, then for every feasible F:

    0 <= <F, Z> = F_(0,0)[1,1] + sum_S w_S <F, A(S)> <= F_(0,0)[1,1] - w_(k=1).

So pw >= w_(k=1). Using only finitely many constraints can only lower the infimum.

The weights came from an interior-point solve whose dual was shifted inward. The checker replay_shift.py then proves the result rigorously:
- every support point is admissible, in exact integer arithmetic (entries in [-1, 1/2], all principal minors >= 0);
- the rows are computed in 80-bit arithmetic from exact rational coefficients, with an explicit per-entry error radius;
- each block of Z, minus its radius, is proved positive definite by exact integer Bareiss elimination.

This replay was written by our project's checker separately from the code that made the certificates. A negative control (an iterate with a negative float eigenvalue) is reported NOT PROVED.

Run (4 processes; about 3 and 11 minutes):

    sh get_zonal.sh /tmp/lb2_zonal
    python3 -I replay_shift.py s1414r_cert_h_r0.npz /tmp/lb2_zonal/5 z_m0e+00 4
    python3 -I replay_shift.py s1418_cert_h_r0.npz /tmp/lb2_zonal/5 z_m0e+00 4

replay_shift.py and zkc.py must sit in the same folder. They need numpy only.

## 3. Larger kernels: stopped, undecided (numerical, not proved)

We also tried to compute pw(14, 22) and pw(14, 24) numerically, using an interior-point method with up to six resumed runs each. Neither run converged to our tolerance (maximum constraint violation 1e-5) within the compute we had.
- At (14, 24) the last iterate has objective 42.882363, with an estimated objective error of 0.715. This gives only a rough numerical range, about 42.88 to 43.60. It is not a rigorous bracket.
- At (14, 22) the last values are about 43.20 to 43.27. These are also not converged.

We cannot say whether pw(14, 24) is above or below 43, and we have stopped this computation. Version 1 already noted that a floating-point solve gives about 43.63 at (18, 18).

## 4. Files added in this version

shiftdual_12dec.tar.gz contains:
- the two certificates;
- replay_shift.py, the checker;
- zkc.py, the program definition;
- the checker's logs (r1414.log, r1418.log and the negative control r1414best.log), and the logs of a rerun on the published zonal store for this version (rerun_r1414.log, rerun_r1418.log);
- MD5SUMS.

## AI use

AI models ran the computations, wrote the code and drafted this text. The rigorous replay was written and run by an AI checker in our project, and it was rerun for this version. No human expert has refereed it.
