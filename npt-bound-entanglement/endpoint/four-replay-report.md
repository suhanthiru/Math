# Four-copy Werner endpoint verification record

28 December 2026, 19:11 UTC. The compact-input reconstruction described as in progress in [four-endpoint.md](four-endpoint.md) has now passed. It supports the computer-assisted proof draft of $q_4(1/2,C)\ge0$ for every complex matrix of rank at most two on four qutrits. The conclusion uses the arithmetic assumptions and the analytic arguments in that draft and its companion notes. This record is a new run by the same research project. It does not constitute independent peer review.

[Download the report and replay logs](four-replay-report.zip) · [Read the proposed proof](four-endpoint.md)

## Inputs and reproduction

Use [four-endpoint-verification.zip](four-endpoint-verification.zip) with the six archives [four-measure.zip](four-measure.zip), [four-frames.zip](four-frames.zip), [four-fill-a.zip](four-fill-a.zip), [four-fill-b.zip](four-fill-b.zip), [four-signs.zip](four-signs.zip) and [four-short.zip](four-short.zip). The older four-replay.zip is unnecessary. The seven archives total 315,210,965 bytes. Their SHA-256 checksums and byte counts are in [audit_replay5.log](audit_replay5.log). The extraction used here matched the release archives on all 53 Python files and 39 other non-document inputs, including the particular proof and sign data. The script [audit_replay5.py](audit_replay5.py) checks the seven archives and, optionally, an extraction. It ignores prose and log differences inside the extraction.

To reproduce, place the seven archives and audit_replay5.py in a directory, extract all seven with their subdirectories preserved into a new directory named replay, then run the following from the directory with the archives. Set the BLAS thread count to one, for example OPENBLAS_NUM_THREADS=1 for OpenBLAS. Enable assertions. The run used Windows x64, Python 3.12.10, NumPy 2.5.4, SciPy 1.18.1 and python-flint 0.9.0. The working tree after replay occupied about 12.31 GB. Allow extra working space during the run.

    python -B audit_replay5.py replay
    cd replay
    python -B -u verify_physical5.py
    python -B -u gap_build5.py
    python -B -u verify_signed5.py

The stage logs below used the functions of gap_build5.py in separate processes to allow concurrent work. This staged directory was built from compact inputs with the signed checker updated as described below. No saved measurement matrix, Cholesky factor, optimization workspace or previously generated support cache was used for the reconstruction. The exact kernel and row checks precede the mathematical use of the correction bound.

## Checks

| Record | Scope | Result |
|---|---|---|
| [clean_physical5.log](clean_physical5.log) | verify_physical5.py including the spin supports | All exact checks passed. Kernel dimension at least 2,327 on 27,564 coordinates. |
| [clean_frames5.log](clean_frames5.log) | gap_build5.frames | All four frame tests passed. |
| [clean_rows5.log](clean_rows5.log) | elementary, equations, transpose(1), transpose(2), transpose(4) | Rebuilt 108,198 rows. The equation bound was below $4.67\cdot10^{-11}$, the largest of three transpose bounds below $5.34\cdot10^{-9}$, before combining allowances. |
| [clean_factor5.log](clean_factor5.log) | gap_build5.factor | Built a fresh triangular factor and checked all 36 lower-triangle blocks. Computed Frobenius defect $1.671\cdot10^{-14}$ or less, at most 105 batches, certified squared gap above $7\cdot10^{-8}$. |
| [clean_signed5.log](clean_signed5.log) | complete released verify_signed5.py | All 1,683 signed blocks, the short tests, upper bounds and correction checks passed. |

The dimension upper bound from the exact inputs and the lower bound from the measured rows give rank 25,237 and kernel dimension exactly 2,327, by [measured-equations.md](measured-equations.md). The role of the triangular factor is to certify the gap after a shift, with its checked rounding allowance. It supplies the estimate $s_{25237}(J\mathcal L)>1/4004$ after the transfer to exact equations. The numerical ranks of optimization outputs play no role in this deduction.

## Correction and earlier trial

An earlier split signed run reproduced the bound $1.0484356812762222\cdot10^{-11}$ and failed its trial cutoff of $5\cdot10^{-12}$. The final proof uses the exact local partial trace giving $\|D_a(W)\|=\|D_b(W)\|=121/144$ on the full Hilbert–Schmidt space and an upper bound on any restriction. This gives a joint adjoint bound below 2.6. See [four-endpoint.md, §6](four-endpoint.md) for the calculation. The sharper operator bound permits a residual budget of $1.25\cdot10^{-11}$ without changing the input coefficients.

The full released signed checker then ran from start to finish in 1,078.94 seconds. It computed the same residual estimate, including long-field and short-spin costs. The upper sum after correction is at most $16739099/20000000=0.83695495$. The largest allowed compensation is $52057/400000000000=1.301425\cdot10^{-7}$, strictly below $1/6250000=1.60\cdot10^{-7}$. In particular this record has a complete signed replay with the final comparisons. The exact repair still uses the rank, kernel and range arguments of the main proof.

The four-copy result allows the lower-copy and restricted-site deductions in the proof. The fresh calculations do not establish nonnegativity for five or more unrestricted qutrit sites.
