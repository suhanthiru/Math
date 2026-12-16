# The kissing number in dimension five

Research snapshot, 16 December 2026. [Read the note](output/pdf/note.pdf) or open the [LaTeX source](note.tex).

**The exact value remains unresolved.** The best range located is **40 to 43**. The four known lower-bound examples were verified with integer and rational arithmetic and in Lean. The upper bound is [Tomar's preprint](https://doi.org/10.5281/zenodo.24093811). We audited its kernel data and one complete matrix block. We did not independently replay the entire level-two certificate. The search did not find 41 points, and the five-antipodal-pair case at 43 remains open. The results here are computer-assisted, without a claim of priority or external peer review.

## What to inspect

| Question | Result | Proof and data |
|---|---|---|
| Can ordinary three-point tests alone reach 43? | The untyped relaxation specified in Section 2 admits 44.7 at all degrees. Size 44 survives a further requirement on the first two moments of integer shell counts with at most 14 contacts. | [Proof](barrier/proof.tex), [rational data](barrier/trial44.7_15.json), [histograms](barrier/counts44.json) |
| How close to antipodal can six pairs be? | At most five unordered pairs in a code of at least 43 points can have dot product ≤ −1 + 10⁻¹⁰. Two checkers verify the expanded coefficient domains. | [Typed certificates, sources and proof](paired/README.md), [second replay](audit_snap.log) |
| What if five pairs are exactly antipodal? | The five lines must have sum of squared mutual products ≥ 245/3788. Among the 33 remaining points, every point has at least two neighbors with dot product < −1/2 − 1/160000. | [Line constraint](paired/orthant.tex), [neighborhood constraints](paired/expansion.tex) |
| Could changing four seed points and adding one work? | No. A 41-point code shares at most 35 points with any isometric copy of D₅, L₅, Q₅ or R₅. All 411 joint optimization trials fell short. | [Construction log and methods](search/README.md), [overlap proof](search/overlap.tex) |
| What could strengthen the four-point relaxation? | A degree-nine polynomial and a contact-count inequality each separate one published (16,16) list. The multiplier degree seven is minimal in the stated family. There is no proof the optimum changes. | [Universal branch](universal/README.md), [two derivations](universal/audit.tex) |
| What was checked in the upper bound? | The 13 × 13 empty-set block, all 490 required zonal files, the 22,622 terms in the Lean source table and the mathematics of positivity under the stated conventions. The source-level argument is outside Lean. | [Data and trust boundary](universal/README.md), [verified runs](checks.log) |

[Unsent drafts](outreach.md) address the two upper-bound authors separately. No correspondence was sent. The outreach file is excluded from the portable research archive.

## Replay

Run commands from this folder. The main replay uses Python 3.12 with NumPy. The numerical discovery scripts additionally require SciPy, CVXPY and Clarabel. No solver, network or package download is needed for the main checks with the local environment.

~~~powershell
.\.venv\Scripts\python.exe reproduce.py
~~~

In a fresh copy, these commands create the environment and run the checks.

~~~powershell
uv venv --python 3.12 .venv
uv pip install --python .venv\Scripts\python.exe numpy==2.5.5
.\.venv\Scripts\python.exe reproduce.py
~~~

See [checks.log](checks.log) for the recorded run. The main suite checks both all-degree certificates twice, the paired signs on three domains, malformed inputs, all zonal data through degree 18 by two moment recurrences, the source table, the trivial block, the two cuts, the saved numerical candidates and the Python overlap proof. Do not run with Python optimization flags. Use `python reproduce.py --extended` to also run the hash-pinned published checker with enlarged domains, the independent Node.js vertex enumeration and the Lean proofs. These extra checks were also run separately. The Node.js command regenerates `search/vertices.json`. Tested with Node.js 24.18.0 and [Lean 4.4.0](https://github.com/leanprover/lean4/releases/tag/v4.4.0). The Lean file imports only Init. The [axiom log](lean.log) reports propext and Quot.sound for each scaled seed theorem. This does not formalize the all-degree obstruction, geometric cap arguments, enlarged intervals or four-point calculations.

To build the note use `tectonic -X compile note.tex --outdir output/pdf` with the project root as working directory. A TeX distribution with the listed packages also works with two LaTeX passes. The note includes five local proof fragments plus the universal audit.

## Coordinate or Gram input

`python seeds.py` regenerates the four integer row sets in [controls](controls). `python check.py` independently checks the known histograms and rejection cases. `python check.py controls/D5.json 40` requires at least 40 points. Replace the file and use a threshold of 41 to test a proposed new code.

A coordinate input is a JSON object with `rows` (five rational coordinates per row) and `norm2` (the common positive squared norm before normalization). Alternatively supply `gram` as the sole key, with a symmetric square matrix of unit diagonal. Use JSON integers or quoted rational numbers such as `"1/2"`. No approximate comparison is used. Elimination checks positive semidefiniteness, including zero pivots, and rank at most five. A valid input with one antipodal pair and a perpendicular vector is `{"gram":[[1,-1,0],[-1,1,0],[0,0,1]]}`.

## Discovering and checking the all-degree witnesses

The two replay programs do not call each other or the search. The JSON files encode ordered triple weights by permutation orbits. The normalization, shell sampling and all-degree tail bounds are in [Section 2](barrier/proof.tex). These files are feasible moment data for an optimization problem. They cannot be interpreted as coordinates or Gram matrices of a spherical code.

~~~powershell
python barrier/verify.py
python barrier/replay.py
~~~

To repeat discovery with the tested package versions, install [requirements.txt](requirements.txt) in the active environment, then run the following. New files use a separate prefix to preserve the checked witnesses. Solver output can differ with thread scheduling, hardware and versions. Only the exact replay establishes validity.

~~~powershell
$env:OPENBLAS_NUM_THREADS=1
$env:RAYON_NUM_THREADS=3
python barrier/find.py 44.7 '[-0.85,-0.79,-0.74,-0.695,-0.43,-0.37,-0.29,-0.21,-0.15,-0.09,0.01,0.08,0.14,0.2,0.5]'
python barrier/counts.py
python barrier/verify.py barrier/new_trial44.7_15.json barrier/new_counts44.json
~~~

The first search maximizes a margin for finite positive semidefinite blocks and rounds the nonnegative weights. The second samples candidate integer histograms, enforces exact moment identities in the model and repairs the rounded system by rational elimination. Both regenerated candidates passed the exact checks. See the separate [search instructions](search/README.md) for the 41-point optimization runs.

## Frontier and source provenance

- [Cohn's table](https://cohn.mit.edu/kissing-numbers/) showed 40 and 43 when checked directly on 16 December 2026. [Cohn and Rajagopal, Section 2](https://arxiv.org/abs/2412.00937) gives all four coordinate descriptions and pair histograms.
- [Tomar on Hexagon](https://hexagonmath.org/2611.00376v1) and the [v3 release](https://github.com/tejasvi/kissing-numbers-lasserre/tree/v3) report the exact 43.99 target. The final Lean hypothesis is positivity on arbitrary finite families of lists of size ≤2, including repeated entries. The two variants use compiled exact checks or kernel-checked rounding with residual bounds. The [universal guide](universal/README.md) identifies the unmodified archive prefixes and hash checks. The original run used about 410 GB peak memory. Other matrix blocks, all four identities and the Lean builds remain outside this replay.
- [Nyam-Osor's original typed result](https://zenodo.org/records/24194413) and [Lean account](https://aixiv.online/abs/2611.01607) exclude ≥6 exact pairs. The reported Lean proof includes both types of spherical kernels. The separate 41/42 pair bounds use an antipodal cap hypothesis. See the [paired guide](paired/README.md) for the harmonic proof, input hashes and adaptation details.
- [Nyam-Osor's December notes](https://aixiv.online/abs/2612.04384) report fixed-kernel obstructions through (16,16) and a floor above 43.55 for the stated (14,18) program. These do not settle (14,20) or (14,24). The new cuts concern one data file, with no assumption that our code independently validated its original primal feasibility.
- [Bachoc and Vallentin](https://arxiv.org/abs/math/0608426), especially Theorem 3.2, gives the projected three-point kernels. The obstruction in this project is limited to the untyped conditions stated in the note. It says nothing against using stronger, typed or four-point conditions.

The portable ZIP contains the note, data and replay code. Its internal SHA256SUMS records the archived files. Large solver environments, TeX caches, Lean binaries and unsent correspondence are omitted.
