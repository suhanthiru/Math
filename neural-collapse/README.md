# Neural collapse after interpolation

Read the [research note](report.md) or the [three-page printable version](output/pdf/neural-collapse.pdf). The [proof](proof.md) gives the reduced model, its attraction result and the sharp step boundary of the limiting linearization. [Methods](methods.md) defines the metrics, ablations, pairing and uncertainty. The [verification record](verification.md) describes what was checked and what remains outside the claims.

Use the [complete reproduction bundle](https://github.com/suhanthiru/Math/releases/tag/neural-collapse-v1) to run the checks below. The bundle includes the dense training traces and dataset. Paths mentioned below refer to its extracted directory.

The code and data are self-contained once dependencies are installed. All commands below run from this directory. No GPU, network access during training or external data directory is needed. The [comparison plan](plan.md), [exploratory checks](followup.md) and [fresh-seed design](validation_plan.md) are included.

## Quick verification

Python 3.12.10 with NumPy 2.5.4 was used on Windows. The original project folder also has local rendering libraries under .deps. The distribution archive omits installed packages and caches. If NumPy is installed, the following commands check the release in seconds.

```sh
python -B reproduce.py hashes
python -B reproduce.py audit
```

The hash command verifies the distributed file versions before regeneration. The audit runs nine tests, checks the dense traces and interpolation brackets, and recomputes headline comparisons from individual runs. It does not retrain the complete experiment. The code requires assertions enabled. For a minimal worked example use the following command with NumPy available to the interpreter.

```sh
python -B -c "import experiment as e; print(e.run(('demo', 0, 'AD', .01, 4000, 96, .35, 16, False))[2])"
```

## Reproduce

For exact dependency versions from a fresh copy install [requirements.txt](requirements.txt) with pip. A project-local option in PowerShell is shown below. The install requires package index access or a local wheelhouse. The runner adds .deps to its subprocess path and directs temporary files and Matplotlib caches into the project.

```powershell
New-Item -ItemType Directory -Force -Path .tmp | Out-Null
$env:TEMP = "$PWD\.tmp"
$env:TMP = $env:TEMP
python -B -m pip install --no-cache-dir --target .deps -r requirements.txt
python -B reproduce.py full
```

Run in a fresh copy to preserve the supplied results. Rebuilding replaces the corresponding generated files. Allow several minutes on a multicore CPU. Four worker processes run the dense grid, each with one BLAS thread. Times vary with hardware. Floating-point roundoff and ReLU boundaries can produce differences across builds. Re-run the numeric checks after rebuilding. Exact hashes describe the supplied files only.

| Command after python -B reproduce.py | Work performed |
|---|---|
| hashes | Compare bundled files against checksums.sha256 using the standard library |
| audit | Run tests and verify stored results, NumPy only |
| replay | Repeat 160 primary endpoints, 200 loss-crossing comparisons and 60 matched momentum checks, then audit |
| core | Regenerate dense and gated experiments, all logs and tables, replay and audit, NumPy only |
| render | Redraw five figures and compile the printable summary from saved results |
| full | Run core and render in sequence |

For narrower runs see [experiment.py](experiment.py), [controls.py](controls.py), [validation.py](validation.py) and [reduced.py](reduced.py). For example, `python -B experiment.py base --workers 2` recomputes only the three-rate Gaussian grid. Direct script calls assume their libraries are on the Python path. All randomization is seeded. Some suites deliberately repeat a prefix or a comparator, so 1,640 dense records do not represent 1,640 independent datasets.

## Where to look

- [Main seed-level endpoints](logs/base/runs.csv), [loss crossings](logs/base/crossings.csv) and [metric histories](logs/base/metrics.csv) use the same layout as the seven other dense suites. See [methods.md](methods.md) for arm codes. The primary rate is 0.01. Step zero precedes any update in the indicated suite. First and stable record the first zero and the first update after the last nonzero error. Warm records the number of steps before a restart.
- Each training.npz contains ce and errors arrays in the row order of the corresponding runs.csv. Columns are updates 0 through the final update. Errors are counts out of 64. Load with `np.load('logs/base/training.npz', allow_pickle=False)`. The initial and final identifiers are the first 20 hex characters of SHA-256 over data plus starting parameters, and over final parameters, respectively.
- [Medians](tables/medians.csv), [paired contrasts](tables/paired.csv) and [coverage](tables/coverage.csv) cover the initial and exploratory suites. Each paired row uses arm a minus arm b. The [fresh results](tables/fresh.csv) keep the 80 additional seeds separate. [Scatter decomposition](tables/decomposition.csv) uses an independent eigendecomposition. [Crossing sensitivity](tables/crosscheck_summary.csv) compares four ways to match CE.
- [Tuning](logs/calibrated/tuning.csv) uses only seeds 100–104. [Classifier centering](logs/calibrated/centering.csv) records the effect of removing the common row after every update. [UCI data and license](data/README.md) identify the only external dataset.
- [Gated trajectories](logs/gated/training.csv), [spectral checks](logs/gated/spectrum.csv) and the [two-million-update check](logs/gated/matched_decay.csv) are separate from the dense experiments. Gated min_margin is the smallest margin observed through that checkpoint. Residual is the maximum coordinate error relative to the predicted stationary weights.
- Figures are available as PNG and vector PDF. View [the fresh validation](figures/validation.png), [scatter comparisons](figures/scatter.png), [time course](figures/trajectories.png), [controls](figures/controls.png) and [gated model](figures/gated.png).

The report is a draft for review. No external publication is part of the reproduction commands.
