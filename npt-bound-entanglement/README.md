# Qutrit Werner states • reproducibility kit

**Four-copy proof draft, pending outside review.** The [proposed proof](endpoint/four-endpoint.md) addresses α = −1/2. A [fresh same-project reconstruction](endpoint/four-replay-report.md) passed under the stated binary64 assumptions. The report links all seven input archives and explains the revised error budget. The arbitrary-copy problem remains open.

The [previous four-copy bound](endpoint/sharp-five.md) covers **−0.499999999 ≤ α ≤ 1** for every complex test of rank at most two. Its fifth replica is auxiliary.

In the endpoint directory run `python -B verify_graded.py` and `python -B verify_sharp5.py` with one BLAS thread and assertions enabled. The [replay guide](endpoint/replay-five.md) and [split arithmetic estimates](endpoint/split-arithmetic.md) describe the binary64 assumptions. The new verifier uses the 18 inputs in [five-sharp](endpoint/five-sharp).

## Earlier verification kit

Read [note.pdf](note.pdf) or [draft.md](draft.md) first. The longer [verification.md](verification.md) describes normalization, orbit sums, integer bounds, and the polynomial tests. All results use the split between the two parties, not between copies.

Use the [complete verification kit](https://github.com/suhanthiru/Math/releases/tag/npt-bound-entanglement-v1) to run the checks below. The archive includes the upstream moment certificates and their attribution notices.

- At one, two and three copies the qutrit threshold is exactly −1/2.
- At four copies the statement for **all** tests is undistillability for −0.4979122768 ≤ α ≤ 1. The unrounded sufficient parameter is in [combined.json](combined.json). The remaining interval near −1/2 is unresolved here.
- At the endpoint for **any** number of qutrit copies we exclude planes containing a product of arbitrary vectors on disjoint pairs and singletons, on either side. The algebraic certificate is independent of the moment files.
- The additional [neighborhood result](neighborhood.md) gives an explicit distance bound around products of full-rank pairs. Run `python -B gap.py` to regenerate [gap.json](gap.json).

## Run the checks

Use Python 3.12 with the two packages in [requirements.txt](requirements.txt). Python 3.12.10, NumPy 2.5.4 and python-flint 0.9.0 were used on 64-bit Windows. Run with assertions enabled. The full kit includes the three compressed source certificates and two unchanged upstream Python modules. The scripts do not download data. They check the source hashes before deserializing.

From PowerShell in this directory, when packages are already available in the local deps directory, run

```powershell
$env:PYTHONPATH = (Join-Path $PWD.Path 'deps')
$env:PYTHONDONTWRITEBYTECODE = '1'
$env:PYTHONUTF8 = '1'
$env:OPENBLAS_NUM_THREADS = '1'
python -B replay.py
```

For a fresh installation in the kit, first set the temporary directory and install the requirements

```powershell
$env:TMP = $PWD.Path
$env:TEMP = $PWD.Path
python -B -m pip install --no-cache-dir --only-binary=:all: --target deps -r requirements.txt
```

With a Unix Python environment containing the two dependencies, run `python3 -B replay.py`. The replay runs each step in a new process, verifies the saved JSON outputs and ends with `ALL PRIMARY CHECKS PASS`. The supplied summary files are regenerated in place. The test machine took 13 minutes 46 seconds. The recorded replay preceded the addition of the standalone singleton check. That check and the pair verification were also run separately on the final code. An optional, slower second algebraic audit runs with `python -B audit_pair.py` after the primary checks.

| Script | Test | Evidence |
|---|---|---|
| test_witness.py | Sparse complex examples and the negative witness for α < −1/2, checked by direct contraction and partial traces | 1–4 copies, seven exact parameters |
| singleton.py | Single-site mixed blocks and complementary sector | All 81 entries for both signs |
| pair_product.py with pairs.py | Ordered Schmidt chamber, all pairs | pair_product.json |
| check_three.py | Three-copy qutrit replay with a thread pool in place of fork | three.log |
| check_four.py | Exact four-copy residuals at t = 4979/10000 | four.json |
| check_neighbor.py | Exact four-copy residuals at t = 2489/5000 | neighbor.json |
| extend.py | Simpler one-certificate extrapolation | extension.json |
| combine.py | Signed PSD differences and five rational spectral comparisons | combined.json |
| audit_pair.py | Independently builds qubit and qutrit operators and checks recorded pivot order | audit_pair.log |
| gap.py | Optional stronger spectral bounds on the corrected pair | gap.json |
| audit_gap.py | Optional independent construction and sign tests of the stronger pencils | audit_gap.log |
| pair_example.py | Optional uncorrected eigenvalue example | −11/9 on a single pair |

For a quick standalone calculation, `python -B extend.py` uses only the Python standard library and the saved summary. This checks the spectral calculation conditional on the supplied residuals. Full replication of the moment identities requires the primary replay.

## Source data and credit

Tejasvi Singh Tomar, [Undistillability of Werner states from three, four and five copies](https://doi.org/10.5281/zenodo.25668346), Zenodo version dated 26 December 2026, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The kit reproduces only the files needed from the following two archives. Their contents in release_ep3 and release_k4 are unmodified. The separate scripts and mathematical extensions outside those directories are part of this draft. The four-copy verifier was written separately after studying the original verification method and data format. No author endorsement is implied.

| Original archive | SHA-256 |
|---|---|
| [release_ep3.tar.gz](https://zenodo.org/api/records/25668346/files/release_ep3.tar.gz/content) | `2314805738a4f41b79eb3c1593e694ad337fe6f52d13e18a70db1acc726ff5e3` |
| [release_k4.tar.gz](https://zenodo.org/api/records/25668346/files/release_k4.tar.gz/content) | `d29ce73b7250d8b542d65f4d8dac2c9ec5d1aa9cd22541e80957e8b9ef18d0d3` |

See [literature.md](literature.md) for scope and citations. To typeset the optional PDF from note.typ use render_note.py with typst 0.15.2, reportlab 5.2.0 and pypdf 7.4.2. None is needed for the math checks.
