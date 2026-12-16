# A degree-nine test of Tomar's four-point bound

The main result so far is a **certificate obstructing this method** at the kernel used by Tomar. The five-dimensional kissing number remains in the interval **40 to 43**. None of the weighted tables represents coordinates for 43 points.

## Results

[Mathematical note](edge-bound.pdf) · [LaTeX source](edge-bound.tex) · [Exact table](certificates/1420.json.gz) · [Independent edge check](standalone.py)

For kernel degrees (14,20) and the extra edge-weighted square in the note, the best possible objective is bounded below as follows.

| Allowed weights in the extra inequality | Certified floor |
| --- | ---: |
| Original \(h_0=(1-2t)t^4(3+4t)^2\) | \(762934872105609/17592186044416>43.36782649\) |
| All nonnegative polynomials in the edge inner product through degree seven, giving total degree nine | \(>43.349\) |
| All such polynomials through degree nine, giving total degree eleven | \(>43.0035\) |

The first witness has 32,770 rows, one singleton, 175 pairs, 4,307 triples and 28,287 quadruples. Every row is an admissible small Gram matrix and every weight is nonnegative. All 60 matrix blocks pass. The added score for \(h_0\) is between 0.38413 and 0.38414. The second polynomial \(h_1=(1-2t)t^2(2+8t+7t^2)^2\) gives a score between −0.48495 and −0.48494. The other two rows use small mixtures with genuine codes from the parent project's controls. These mixtures pass the full indicated families simultaneously.

By weak duality this excludes an objective below 43 even if the inequalities are enforced pointwise everywhere. The same conclusion holds with any sum-of-squares slack degree using those kernels and edge cuts. Extra constraints or larger kernels require new tests. The bounds in this table use no prescribed-size marginal equations.

The two cuts are independent even with all degree-six nonnegative edge weights and all positive semidefinite kernels on sets of size at most two. [fixed5.py](fixed5.py) checks the example with prescribed size five. [Edge.lean](Edge.lean) proves the edge-square expansion and its sign for scaled nonnegative integer inputs in Lean 4.4. The proof uses only `Init` and its reported axiom is `propext`. It does not formalize the matrix or domain checks.

## Verification from the project root

The first commands require Python 3.10 or later and the standard library. They replay the domains, both signed scores, all univariate localizers for the reported mixtures, and the independence example.

```powershell
python -B level2/standalone.py 1420
python -B level2/fixed5.py
python -B level2/independence.py
python -B level2/singletons.py 18
```

To include all kernel matrices, choose either or both of the next two routes. The first invokes the unmodified, hash-pinned integer checker supplied by [Uchral Nyam-Osor](https://doi.org/10.5281/zenodo.25132574). It expands the exact table into `level2/scratch`. Expect hours on one CPU core. Python optimization intentionally stays off. Optionally set `$env:LB2_FLINT=1` after installing python-flint 0.9.0 for faster arbitrary-precision polynomial evaluation.

```powershell
python -B level2/standalone.py 1420 --matrices
```

The second uses NumPy for typed array storage, Python integers, and a small native Rust library for certified fixed-point matrix enclosures. No GPU or optimization solver is required. The proof uses exact fraction-free determinant checks after subtracting a rigorous error bound. On Windows with Rust installed, run

```powershell
.\level2\compile_exact.ps1
python -B level2/exact.py level2/certificates/1420.json.gz 14 20 4
```

On other little-endian 64-bit platforms, create `level2/scratch` and compile from the root with `rustc --edition 2021 -C opt-level=3 -C overflow-checks=yes -C panic=abort --crate-type cdylib level2/exact.rs -o level2/scratch/exact.dll`. The filename serves as a local library path. Only the Windows build has been tested here.

The two matrix verifiers use the same published zonal files. To inspect their mathematical positivity on arbitrary frames, run `python -B universal/zones.py 14` and `python -B universal/rezones.py 14`, as explained in [the parent audit](../universal/README.md). Weak duality for the obstruction uses the kernel coefficient matrices and PSD coefficient blocks. Validity as a spherical-code upper bound also uses positivity of the zonal kernels.

## Formulation and search

[degree9.jl](degree9.jl) is an integration file for the sampled Julia setup of [Tomar v3](https://github.com/tejasvi/kissing-numbers-lasserre/tree/v3), commit `46c736df93e9fbd84a185b5b83a67930ae92526c`. Include the file and call `add_degree9!(problem, dl)` after `L.las2_problem` and before `ClusteredLowRankSDP`. Alternatively use `add_edge_family!(problem, dl, 7)` for the two 4 by 4 blocks. Use fresh caches and include the same term in the rounding and verification equations. The adapter was checked against the published source interface. The actual search here used a separate implementation of the pointwise moment problem.

The numerical construction is optional. It uses NumPy and SciPy, with optional CuPy and CUDA for large dense normal equations. Build the numerical Rust libraries with `.\level2\build.ps1`. For the original run the BLAS and OpenMP environment variables were set to 3 and 4 threads. The initial table came from Nyam-Osor's 12 December addendum. A symmetry reduction and moment-preserving subsampling produced the smaller support. A few last bits in floating-point arithmetic can change the path. The saved dyadics are authoritative.

```powershell
$env:OPENBLAS_NUM_THREADS=3
$env:OMP_NUM_THREADS=4
python -B level2/quadrature.py
python -B level2/multiplier.py
python -B level2/fit.py 14 20 k1420 --gpu --steps 110 --target 43.31 --shift 0.000002 --mu 0.0001 --pshift 0.08 --refine 2 --reg 5e-14
python -B level2/export.py level2/scratch/k1420-best.npz 14 20 level2/scratch/a1420.json
python -B level2/exact.py level2/scratch/k1420-best.npz 14 20 4
```

The stopping rule selects an interior candidate after the first iterate with a sufficiently large objective and numerical positive definiteness. Exact verification uses the **unshifted** matrices. The sampled dual does not give a universal upper bound. Checking only a finite set of Gram matrices cannot establish its sign over the continuum.

The source for the discovery pipeline is split between `atoms.py`, `model.py`, `rows.rs`, `condition.py`, `support.py`, `quadrature.py`, `ipm.py`, `gpu.py`, `device.py`, `gpuip.py`, and `fit.py`. Additional files test polynomial multipliers, rooted constraints and size-conditioned marginals. Only exact replay scripts and explicitly identified data enter the stated bounds.

## Earlier controls and provenance

`edge.py` uses dyadic arithmetic on the five published lists. The source tables are the four November examples and December's (14,18) certificate in [Zenodo 25132574](https://doi.org/10.5281/zenodo.25132574) and [the earlier deposit](https://zenodo.org/records/24575492). `mix.py 1418` and `thin.py` test the independent repairs at the smaller kernel. For the thinning example run

```powershell
python -B level2/edge.py
python -B level2/mix.py 1418
python -B level2/exact.py 1418 14 18 4
python -B level2/thin.py level2/scratch/small.npz level2/scratch/thin1418.npz .9915 11 --floor 43.18
python -B level2/exact.py level2/scratch/thin1418.npz 14 18 4
```

The project includes the original checker and addenda for attribution. The zonal archive comes from [Tomar's supplement](https://doi.org/10.5281/zenodo.24093810). The four 40-point controls follow [Cohn and Rajagopal](https://arxiv.org/abs/2412.00937). This is computational work prepared for independent review, with no claim of priority or peer review.
