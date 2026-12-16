# Exact lower bounds on the level-2 Lasserre bound for the kissing number in dimension five at small kernels

Uchral Nyam-Osor (director of an AI-assisted research project), Ulaanbaatar, Mongolia. November 2026.

## Summary

The kissing number in dimension five is known to satisfy 40 <= tau_5 <= 43. The upper bound 43 is due to Tomar [T] (a preprint, not refereed), who used the level-2 Lasserre program of de Laat, Leijenhorst and de Muinck Keizer [LLM] at kernel degrees (14, 20) with sum-of-squares degree 20.

We fix the kernel degrees (d1, d2) of that program and consider its pointwise value v(d1, d2). This value is a lower bound for every sum-of-squares version (d1, d2, delta) of the program with the same kernel. Below we give exact primal witnesses proving the following theorem.

**Theorem.** For the level-2 program for the kissing problem in R^5 (n = 5, s = 1/2), as defined in the package LasserreSphericalCodes [LLM]:

| kernel (d1, d2) | v(d1, d2) >= N, with N exact | N (truncated) | atoms |
|---|---|---|---|
| (8, 8)   | 6514743169289 / 2^37  | 47.400995167 | 42,505 |
| (10, 10) | 12660679060825 / 2^38 | 46.059282106 | 38,748 |
| (14, 14) | 48592925230207 / 2^40 | 44.195008040 | 65,384 |
| (16, 16) | 23911799493357 / 2^39 | 43.495309898 | 65,384 |

**Consequences.**
- At kernels (8,8), (10,10) and (14,14), no level-2 certificate (any sum-of-squares degree) can prove tau_5 <= 43.
- At kernel (16,16), no level-2 certificate can prove tau_5 <= 42.

The theorem says nothing about larger kernels. It is a statement about the method, not about tau_5.

## The program and the witness

We use the notation of the package [LLM] (file las2.jl). The pointwise program at kernel (d1, d2) is:

    v(d1,d2) = inf F_(0,0)[1,1]
    subject to:  F_lam PSD for every lam,
                 <F, A^(1)> <= -1,
                 <F, A^(k)(S)> <= 0 for every admissible S with |S| = k in {2, 3, 4}.

A set S is admissible if it consists of unit vectors in R^5 with pairwise inner products in [-1, 1/2]. The A^(k)_lam(S) are built from the zonal blocks exactly as las2_constraint builds them.

A witness consists of:
- a number N;
- atoms S_i, with rational Gram entries over 2^40;
- weights z_i >= 0;

such that W_lam = E_11[lam = (0,0)] + N A^(1)_lam + sum_i z_i A^(k_i)_lam(S_i) is positive definite for every lam.

Weak duality then gives the bound. For every feasible F:

    0 <= <F, W> <= F_(0,0)[1,1] - N,

so v(d1, d2) >= N.

The witnesses were found by a floating-point interior-point solve on a fixed sample of admissible atoms. The atoms were then rounded to exactly admissible dyadic points, and the weights were adjusted until W was strictly positive definite. Because the atoms are a sample, each true value v(d1, d2) is higher than the N proved here.

For context only (floating-point lower estimates, not proved): our solver gives about 43.87 at (16,16) and about 43.63 at (18,18).

## Verification

Each witness was checked by two exact programs written separately.

1. **lb2_check.py** uses only the Python standard library and integers; an optional python-flint path gives the same integers. It checks:
   - that every atom is admissible, using integer principal minors;
   - that every z is >= 0;
   - that every block of W is positive definite, using all leading principal minors by fraction-free Bareiss elimination.
2. **lb2_own2.py** is a second checker written directly from las2.jl and the zonal-matrix code of [LLM], not from lb2_check.py. It uses exact python-flint rationals and an exact LDL^T. For (16,16) it was run in 12 parts and then merged with --mergeonly.

Both programs accepted all four witnesses. On the (8,8) witness, lb2_check.py rejected four negative controls: N = 47.6, N = 48.5, weights scaled by 1.01, and one inadmissible atom. The reviewer's checker (lb2_own.py, 14 November 2026; lb2_own2.py has the same core) rejected N = 47.6, and on 27 November 2026 lb2_own2.py again accepted the (8,8) witness and rejected N = 47.6.

The zonal polynomial files (pol-5-2-[l1, l2]-i-j.txt, degree <= 18) were exported from LasserreSphericalCodes. We did not re-derive them from first principles. Instead the reviewer's checker tested them on 14 November 2026: the D5 configuration is accepted at N = 40 (PSD test) and rejected at N = 41 at kernels (8,8) and (10,10), and a random 7-point set is accepted at N = 7 and rejected at N = 8.

How to check:

    sh get_zonal.sh /tmp/lb2_zonal           # prints the zonal dir and checks all 1115 file hashes
    python3 -I lb2_check.py witness_8_8.json /tmp/lb2_zonal/5
    python3 -I lb2_own2.py witness_8_8.json /tmp/lb2_zonal/5     # needs python-flint

Running times on one core: (8,8) about 2 minutes with lb2_check.py. (16,16) takes several core-hours; use LB2_FLINT=1 with lb2_check.py.

## Files

- witness_8_8.json, witness_10_10.json, witness_14_14.json, witness_16_16.json. In each, N = Nnum / 2^ZQ, and each atom is [k, Gram entries (upper triangle) * 2^Q, weight * 2^ZQ].
- lb2_check.py: standard-library exact checker.
- lb2_own2.py: independent exact checker (python-flint).
- zonalstore_5.tar.gz, zonalstore_5.sha256, get_zonal.sh: zonal polynomial files with per-file hashes.
- SHA256SUMS.

## Credit and use of AI

The level-2 program, its code and the zonal files are those of de Laat, Leijenhorst and de Muinck Keizer [LLM]. The bound tau_5 <= 43 is Tomar's [T]; nothing here improves it.

This note comes from an AI-assisted research project directed by the author. AI models did the computations, wrote the code and drafted the text. Every number stated as a theorem is checked in exact arithmetic by the two programs above. The second program was written separately as an independent check. No human expert has refereed this note.

## References

[LLM] D. de Laat, N. Leijenhorst, W. H. H. de Muinck Keizer, Optimality and uniqueness of the D4 root system, arXiv:2404.18794 (code: LasserreSphericalCodes).

[T] T. S. Tomar, The kissing numbers in dimensions five, six and seven are at most 43, 76 and 132, Zenodo, https://doi.org/10.5281/zenodo.24093811 (v3, 12 Nov 2026; all versions: https://doi.org/10.5281/zenodo.23638108). Not refereed.
