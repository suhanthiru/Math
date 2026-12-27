# Verification record

**Scope.** The numeric results are for the training sets and hyperparameters described in [methods.md](methods.md). The proof applies to a special activation sector. The checks below provide computational evidence and implementation checks. No theorem prover or external reviewer has certified the proof.

## Computational checks

The reference environment is Windows AMD64, CPython 3.12.10, NumPy 2.5.4 with scipy-openblas, float64, one BLAS thread per process. The run used up to four worker processes per dense suite. The supplied [versions](requirements.txt) include the optional rendering stack.

| Check | Observed outcome |
|---|---|
| Dense execution | 1,640 records, all reached and ended at strict zero training error. There are shared streams and repeated prefixes. |
| Full loss and error histories | 12,321,640 update records including initialization, matched to 77,991 geometry snapshots and 6,010 valid downward crossings |
| First-zero definition | All primary runs stayed correct after first zero. Across all suites, 106 records temporarily lost interpolation. The first stable step is saved separately. |
| Gradient and update tests | Finite-difference directional derivatives, analytic moment sums, log loss with ties and large margins, exact simplex and covariance checks, and deterministic replay passed. |
| Dense replay | All 160 primary final parameter digests matched. Separate full covariance matrices and a pseudoinverse reproduced NC1. |
| Prefix integrity | Every initial 4,001-point trace matched its 40,001-point extension. The calibrated SGDW traces matched the corresponding common-start controls. |
| Classifier shift | Projecting AdamW to zero row sum without touching buffers gave a worst centered-logit discrepancy of 2.63 × 10⁻¹³ across 20 seeds at 100-step intervals. |
| Momentum equivalence | 60 SGDW runs of 4,000 updates agreed with the transformed coupled updates to 6.83 × 10⁻¹⁴ in maximum absolute parameter error. |
| Loss matching | The 200 original and fresh trajectories used for the main 0.01 comparison were replayed. Interpolation of weights and of log-loss-indexed metrics gave identical counts in each highlighted category. |
| Reduced model | An independent dense ReLU network on one-hot examples with initially negative inactive weights reproduced the gated update for 200 steps. |
| Curvature and stability | Finite differences verified the class-block Hessian and the full update Jacobian for three different block sizes. Three low-margin examples checked the small-step result with reversed beta ordering. |
| Printable note | Three pages, selectable main text and source links checked. Each page was rasterized with Poppler and inspected. |

The primary replay uses the same trainer. Its independent parts are the second covariance calculation, analytic moment and row-sum checks, direct loss reconstruction, finite differences and an explicitly coded dense realization of the gated updates. These checks complement an independent review by the coordinator.

## Gated predictions

At four classes, 16 examples per class, decay 0.6, epsilon 10⁻⁸ and betas 0.9 and 0.999, the predicted margin is 5.55543927. The limiting Jacobian's critical step is 2.19233034. Its spectral radius evaluated at 99%, 100% and 101% of that step was 0.99990818, 1.00000000 and 1.02951356. The nearest eigenvalue at the boundary was within 1.34 × 10⁻¹⁵ of −1. This tests the reduced active variables. Preserving negative off-gate ReLU parameters also requires step times decay below one. The trajectories use step 0.01.

The eight AdamW trajectories retained strict positive margins. At 20,000 updates their worst maximum parameter error was 0.01686, exceeding the intended 10⁻⁵ tolerance. The extended 120,000-step check reduced this to 1.19 × 10⁻⁶, with maximum simplex defect 5.16 × 10⁻⁷ and maximum R below 4.84 × 10⁻¹⁹. All SGD comparison trajectories reached maximum parameter error below 3 × 10⁻¹³ at the same budget. These are finite precision measurements.

With decay 0.001 and otherwise unchanged AdamW settings, the eight additional tests began around the corresponding different equilibrium. At 40,000 updates the worst parameter error was still 0.195. At two million updates it was below 4.93 × 10⁻¹⁰. The arithmetic uses the sum of wrong probabilities for the negative target-class softmax residual. This slow regime is one reason to distinguish convergence guarantees from short-run observations.

## Rebuild procedure

**All 57 generated files matched byte for byte**, including all 38 log files, 8 tables, 10 figure files and the three-page research note. The main runner took 899 seconds on this machine with some supplementary checks running concurrently.

The clean working directory started with source files and the bundled data, without the logs, tables or figures. It used the same Python installation, libraries and hardware. The main runner regenerated the experiment suites, reduced trajectories, tables and plots. The extra loss-matching and momentum checks were also executed there as separate commands while the main job was running. Both are now part of the full runner. In an early standalone invocation the momentum script expected an existing tables directory. The CSV writer now creates parent directories and the clean standalone rerun succeeded.

Compare the resulting tree with the original via `python -B compare_rebuild.py .tmp/clean` after building a copy in that subdirectory. The comparison only reads generated paths under logs, tables, figures and output/pdf. A pass demonstrates repeatability in this environment. It does not establish platform independence.

## Recheck

Run `python -B reproduce.py audit` for stored-result and unit checks. Run `python -B reproduce.py replay` for the additional endpoint, interpolation and momentum comparisons. The [audit log](audit/checks.txt) records the numerical assertions. The [replication ledger](audit/rebuild.csv) pairs each output hash with its regenerated counterpart.
