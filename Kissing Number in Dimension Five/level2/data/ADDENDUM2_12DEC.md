# Addendum 2 (12 December 2026, evening): a better rigorous floor at kernel (14,18)

Uchral Nyam-Osor (director of an AI-assisted research project), Ulaanbaatar, Mongolia.

The bound tau_5 <= 43 is due to T. S. Tomar (preprint, https://doi.org/10.5281/zenodo.24093811). Nothing here is a bound on tau_5, and we claim no priority. Version 1 (NOTE.md) and version 2 (ADDENDUM_12DEC.md) are unchanged.

## Theorem (rigorous)

For the pointwise level-2 program pw(d1, d2), as defined in ADDENDUM_12DEC.md (our own implementation zkc.py, with the zonal files of version 1):

| kernel (d1, d2) | rigorous floor | certificate |
|---|---|---|
| (14, 18) | pw(14,18) >= 43.5584970947 | q1418_it75_final_cert.npz (candidate z_best) |

This replaces the version-2 floor pw(14,18) >= 43.2855471590.

At (14,14) the version-2 floor pw(14,14) >= 43.9889346724 stays the best. The new certificate q1414a_cert.npz proves pw(14,14) >= 43.9870888497, slightly lower. We include it only because the review below checks it.

## What this says and what it does not

- Since the value is a floor above 43, no certificate of this program at kernel (14,14) or (14,18), of any sum-of-squares degree, can prove tau_5 <= 42.
- It says nothing about (14,24) or larger kernels. At (14,24) the question is undecided (see ADDENDUM_12DEC.md, section 3).
- "Rigorous floor" applies only to the floors stated in the two addenda. Every other number in them is a floating-point estimate.

## How it is proved

The weak-duality argument is the same as in ADDENDUM_12DEC.md, section 2. The certificate gives admissible sets S and weights w_S >= 0 with Z = E_(0,0) + sum_S w_S A(S) positive semidefinite, and then pw >= w_(k=1).

Two separately written checkers accept the (14,18) certificate:
1. ind_replay.py, written by our project's checker:
   - exact rational admissibility of every support point;
   - rows in long double with a deliberately inflated error bound;
   - its own Jacobi scaling;
   - a rigorous eigenvalue lower bound (Ritz residual and orthogonality defect) on every block.
   Result: certified minimum eigenvalue 5.84e-8 against a maximum error radius of 1.35e-7, with the binding block's radius much smaller (log mine1418f.log; review CERTSHIFT_REVIEW.md).
2. replay_shift.py from version 2:
   - exact admissibility;
   - error-bounded rows;
   - exact integer Bareiss positive definiteness.
   It was rerun on this certificate for this version (rerun_q1418.log).

Run:

    sh get_zonal.sh /tmp/lb2_zonal
    NP=4 python3 -I ind_replay.py q1418_it75_final_cert.npz /tmp/lb2_zonal/5 . z_best

Run it in the folder that holds zkc.py. It takes about 16 minutes on 4 cores.

## Files added in this version

newton_12dec.tar.gz contains:
- the two certificates;
- ind_replay.py and zkc.py;
- the review CERTSHIFT_REVIEW.md and its logs;
- the rerun log;
- MD5SUMS.

## AI use

AI models ran the computations, wrote the code and drafted this text. The review and the independent replay were written and run by an AI checker in our project. No human expert has refereed it.
