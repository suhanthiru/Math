# Pair-span obstruction and discovery searches

All scripts take the parent folder's `laderman.json` in row-major input, input, output order. From the project folder run

```text
python search/projection.py
python search/universal.py
python search/modular.py
python search/scout.py
```

The proof checkers use the Python 3.10+ standard library. The discovery scripts use NumPy. Recorded runs used Python 3.12.14, NumPy 2.3.5 and one BLAS thread. Run without `-O` so the experimental scripts' assertions are enabled. Output paths for the discovery scripts are relative to their own directory. Re-running overwrites the experimental JSON logs.

## Exact obstruction over every field

For any putative decomposition into at most 22 nonzero terms, consider its rank-one matrices obtained by grouping a pair of factors. Let S be the span of the corresponding 23 Laderman matrices. In each of the three pairings, **at most 16 terms can have their paired matrix in S**, and the images of all candidate pairs modulo S must span at least two dimensions. This restricts arbitrary putative solutions, including ones with dense factors. It does not exclude solutions satisfying these inequalities.

The proof is in [projection.tex](projection.tex). [projection.py](projection.py) recomputes the tensor identity, exterior-power eliminations, induced matching enumeration, small-subset rank bounds and the final 12 substitution obstructions. The supplied [koszul.json](koszul.json) uses zero-based indices. Each record identifies the cyclic shift, the omitted sextuple H, three selected output coordinates and eleven 27-component integer row vectors. The verifier checks independence after arbitrary substitutions using exact row reduction. Integer arithmetic and rational back substitution suffice over characteristic zero. [universal.py](universal.py) independently checks the result over **every field** using unit pivots and integer duals pairing to ±1. The latter program also exhausts all sextuples directly.

[find_koszul.py](find_koszul.py) is optional discovery code and would overwrite the row certificates if run. It uses floating-point nullspaces to search on row vectors of the form u ⊗ t, taking u from hyperplanes through eight retained first-mode factors and t from projected output factors. Each accepted row adds all of its unknown coefficient rows to the constraints on future columns, then its known row. The proof checker ignores the discovery algorithm. Verify any regenerated certificates with `projection.py`.

## Numerical search and reconstruction

[scout.py](scout.py) minimizes the squared Euclidean norm of 729 residuals. Each run uses damped Gauss–Newton with a complex-linear Jacobian where relevant. Rescaling after each accepted step equalizes the three factor norms of each term. The starting random generator is NumPy's default with seed 22333.

* For each of the 23 deletions of one Laderman term, perturb all retained nonzero entries by independent Gaussian noise of standard deviation 0.05 and keep every original zero fixed. Refine up to 45 steps.
* Release every zero, add Gaussian noise of standard deviation 0.06, rebalance, use 60 alternating least-squares sweeps and refine up to 110 steps.
* Start 8 unrestricted real and 4 unrestricted complex runs with independent Gaussian entries scaled to mean squared magnitude 1/9. Use 120 alternating least-squares sweeps and up to 160 refinement steps.

The absolute Frobenius residual is unnormalized. The table gives the recorded minimum in each family and, for that same run, its largest rank-one summand norm.

| Family | Starts | Minimum residual | Largest term norm | Fewest failed entries over all reconstructions in family |
| --- | ---: | ---: | ---: | ---: |
| Fixed support | 23 | 1.00000 | 5.21 | 1 |
| Released | 23 | 1.00000 | 73.25 | 1 |
| Fresh real | 8 | 0.0551965 | 570.89 | 415 |
| Fresh complex | 4 | 0.118454 | 439.56 | 489 |

For each run, scale a largest-magnitude entry of each of the first two factors to one and absorb the product in the output factor. Round each real and imaginary part separately using rational denominator bounds 2, 4 and 16. Clear denominators in each factor space and evaluate all 729 entries with Python integers, expanding complex products exactly in Q(i). None of the 174 attempts was an identity. A rescaled 23-term positive control passes. [scouts.json](scouts.json) stores the errors for all runs and floating factors for each family's best residual. Values can vary across numerical libraries. Large summands and a small residual do not prove convergence, an exact decomposition or a degeneration.

## Odd-prime search

[modular.py](modular.py) examines the four AB sextuples H left by the rank-three test. It retains the 17 complementary Laderman AB matrices with completely free output factors. Each of five additional rank-one matrices can be chosen independently from the projective dictionary

```text
(a bᵀ),   a ∈ span(a_i,a_j),  b ∈ span(b_i,b_j),  i,j ∈ H,  i ≠ j,  a,b ≠ 0.
```

For each prime let K span the 17 retained matrices. Let B be K plus the space spanned by the nine AB slices of T. The script checks dimensions 17 and 20 in the prime field. Any completion by five matrices must cover the three-dimensional quotient B/K. Thus their images modulo B span at most two dimensions. No dictionary item maps to zero, and each projective point has fewer than four dictionary preimages. A single projective point with its preimages can therefore span at most two dimensions of B/K, since one dimension already goes to the nonzero image modulo B. Two independent image directions cost two dimensions on top of the three required. Hence a solution requires five independent matrices modulo K whose projective images modulo B lie on one line.

For each projective point, quotient by its direction and group the remaining points by projective equality there. These groups enumerate lines through that point. The code skips duplicates and lines with fewer than three distinct points because the two largest fiber sizes sum to less than five. On each remaining line, the rank of all dictionary preimages modulo K must be at least five. Equality would span B/K in their span modulo K and permit an output-factor solve. All cases fail this test.

| Prime | Dictionary size per H | Distinct images | Lines with ≥5 dictionary preimages per H | Seeds |
| --- | ---: | ---: | ---: | ---: |
| 3 | 198 | 192 | 18 | 0 |
| 5 | 486 | 480 | 174 | 0 |
| 7 | 894 | 888 | 234 | 0 |

The results are in [modular.json](modular.json). The finite-field calculation excludes this dictionary family over the tested prime fields only. The all-field result above has an independent proof and excludes even unrestricted choices of the five added matrices for these H.

With no full-target seeds to lift, an explicit control tests the lifting path. Delete the last Laderman term and use the punctured target T − e₉ ⊗ e₉ ⊗ e₉, where e₉ is the last standard vector. Introduce a nontrivial scaling by 2 and its inverse modulo p. For the cubic parameterization f and punctured target D, solve

```text
J_f(x) Δ = (D − f(x)) / p^k  mod p,    x ← x + p^k Δ.
```

Use a fixed Jacobian modulo p, set free corrections to zero and verify each step to p⁵. Reconstruct rationals of numerator magnitude and denominator at most floor(sqrt((p⁵−1)/2)), with denominator prime to p. The resulting control passes all 729 exact entries over Q for each prime. The control establishes only a 22-term expression for the punctured target. No 22-term expression for T was obtained.
