# Independent replay of the December certificate

Run all commands from this directory, `correia/`. Exact checks use only Python 3.10+ and Rust with the standard library on a 64-bit machine. The recorded runs used CPython 3.12.14 and rustc 1.97.0 for x86-64 Windows. Compile with overflow checks enabled. Keep Python assertions enabled.

## Inputs and provenance

Tomás Correia, *An Exact Seven-Vertex Upper Bound Below 0.557305 for Turán's Tetrahedron Problem*, [Zenodo v1.0, 16 December 2026](https://doi.org/10.5281/zenodo.25262954), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The archive and its two extracted files, `paper.tex` and `verify_turan_3graph.py`, are unmodified. `record.json` stores the Zenodo metadata. The other scripts in this directory implement independent computations or adaptations as indicated below.

If the [source archive](https://zenodo.org/records/25262954/files/turan-tetrahedron-0557305-sources.tar.gz) is absent, download it with its original filename. To restore the extracted files, run `tar -xzf turan-tetrahedron-0557305-sources.tar.gz`. No network is needed with the bundled archive.

| File | SHA-256 |
|---|---|
| `turan-tetrahedron-0557305-sources.tar.gz` | `1e05f4d9e1884c4c032ab975e52c294c4ff5c8e5ca1dc34c8b79b037c3652ef9` |
| `verify_turan_3graph.py` | `c4e2dc052ed164534e452db3b2f7a31483b38b657ed83ee34eed92f75f51dec1` |
| `cert.bin` | `0ff0295da1296d8c00cf8a8f3ca0912c6a2412070ea865a375e7ff03e2f08029` |
| `hosts.txt` | `feb59aadc7ff8fced3634beeebd05645f92ffd01f8427f2b601b61b1c1ad49c3` |
| `../candidate.json` | `6b18a89092fb62d4bc04e47e5f02ab21ecc37aabe931a6cc9faa8947c55c0c4f` |

## Independent audit

```powershell
python -I -B decode.py
rustc --edition=2021 -O -C overflow-checks=yes audit.rs
.\audit.exe
python -I -B spot.py 34355544064 34124858368
python -I -B slack.py
```

On Linux or macOS, replace `.\audit.exe` by `./audit`. The decoder checks both input hashes and extracts just the 27 integer records without running the supplied verifier. The Rust program produces `hosts.txt` with LF line endings and one space-separated row per isomorphism class. Fields in order are mask, D L1, D L3, D L5, Wb, W and automorphism order, in the notation of [the note section](section.tex). Its census is independent of the supplied Python algorithm. The expected maximum for the December score multiplied by D is 35109959657848966980. Taking the maximum ratio on the same hosts yields 850186860353465557 / 1525535873058100000. See [audit.log](audit.log), [spot.log](spot.log) and [slack.log](slack.log).

## New certificate

```powershell
rustc --edition=2021 -O -C overflow-checks=yes cuts.rs
python -I -B validate.py ../candidate.json
python -B peak.py
```

The validator depends on the preceding independent audit. The Rust helper rechecks the shifted five-root weights, enumerates all 720 permutations for every six-root term and aggregates link coefficients by labelled six-root mask. It writes `moments.bin` for the Python comparison. Run one validator at a time. The helper's record holds a 64-bit host, two signed 64-bit sums and two signed 128-bit Hessian sums in little-endian order. Python scales all scores by D times 10^24, checks a strictly positive denominator on every host, and compares by integer cross multiplication. The inputs are fixed integers. Each Hessian term has nonnegative weight k/10^12 and direction z/1000. Each Gram multiplier is (1 + shift/10^12)^2. With the pinned candidate, the expected maximum is

```text
686282206202669043063694223482811147379 / 1231435606249638957500000000000000000000
```

The [validation log](final-validation.log) uses the trial filename with the same SHA-256. For an independent check of the maximizing orbit, `peak.py` expands all 5040 orders of mask 1073740800, including the new Hessian and signed terms. Each matching six-root type receives weight equal to the number of its distinct labellings. See [peak.log](peak.log). This script imports `spot.py` from the current directory.

## Optional cross-comparison

```powershell
python -I -B upstream.py
```

This run executes the pinned Python verifier after removing the Linux-specific address-space cap and memory reporting and adding one exact multiset comparison against `hosts.txt`. It needs more memory than the original checker. It checks the published digest, 88 full expansions, and multiset equality of every edge count and four scaled terms with their multiplicities. See [upstream.log](upstream.log). To repeat the original unmodified Linux run use `python3 -I -B verify_turan_3graph.py` on Linux.

The NumPy module `hessian.py` only proposes directions from a dual solution during discovery. Its floating-point results do not enter the proof. The root-level `verify.py` provides a second exhaustive route for the new candidate based on the supplied Python census.

