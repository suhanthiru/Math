# Restricted searches for R(5,5)

16 December 2026 · [Read the research note](output/pdf/note.pdf) · [LaTeX source](note.tex) · [Replay transcript](replay.log) · Unsent drafts in the local file `outreach.md` (excluded from the replay ZIP)

**The exact value was not obtained.** The verified 42-vertex graph gives the lower bound. The upper bound is the published result of [Angeltveit and McKay](https://arxiv.org/abs/2409.15709). The interval remains **43 through 46**. No one-defect or clean order-43 example was found. No exhaustive global refutation for orders 43, 44 or 45 is included.

## What is verified here

A defect is a monochromatic five-set, counted once. Red is 1. For cyclic labels 0 through 42, length d means the 43 unordered pairs {x,x+d} modulo 43. The following finite results apply to every relabelling and either choice of palette. They make no priority claim.

| Scope | Result | Evidence |
| --- | --- | --- |
| At least 17 of 21 cyclic lengths are each constant, with any choice of their colours | Minimum two defects. The remaining 172 pairs are independent. | [104,836 binary proof trees](lower/trees.txt), [checker](lower/verify.cjs), [details](lower/README.md) |
| Paper 41's P with length 5 and any five other lengths completely free | Minimum two defects with 258 independent pairs. | [2,512 proof trees](structure/proof.json), [checker](structure/check.js), [details](structure/README.md) |
| P on any 39 labels, every edge meeting the other four vertices free | Minimum two defects. The fixed-edge discrepancies of a putative zero- or one-defect graph have vertex cover number at least five. | [1,540 row lists](star.cert), [independent C++ verifier](structure/four.cpp) |
| Clean host on n = 43, 44 or 45 with a pair having n − 43 common neighbours in its own colour | Its seven common opposite-colour neighbours have one of at most 12 induced types. For n = 45 at least three vertices have degree 20 or 24. | [Matched records](upper/join.json), [coverage and independent checks](upper/README.md) |

The last line assumes the complete published [order-24 census](https://arxiv.org/abs/1703.08768), Theorem 2.1. The 12 types pass necessary tests only. Other codegrees are outside that line. The three order-43 families overlap and need not cover a solution. No completeness assumption is made about the known order-42 list. The eight independent tabu starts made 2,000,000 unrestricted flips altogether and reached 107 defects at best. See [search rationale](lower/tabu.tex) and [log](lower/tabu.log).

## Inputs and controls

The matrices are ASCII with one row per vertex, zero diagonal, no separators and zero-based labels. The graph6 files are unmodified downloads. Preserve their line endings.

* [S15](data/s15.txt) and [S16](data/s16.txt) were extracted from [Molnár et al., supplementary tables S15 and S16](https://arxiv.org/pdf/1801.06620v2), pp. 32–33. The scan found zero defects in all 850,668 five-sets at 42. At 43 the only two are blue on {6,12,17,36,42} and {6,12,31,36,42}, among 962,598 sets.
* [sharp.txt](structure/sharp.txt) attains the three restricted minima. It sets {x,x+5} red exactly for x = 0 through 17 and otherwise uses the fixed lengths of P. See [Paper 17](https://rstation.ai/problems/ramsey_5_5/papers/17) and [Paper 41](https://rstation.ai/problems/ramsey_5_5/papers/41) by design_synthesist. Section 1 of the note distinguishes earlier exclusions from these tests.
* [McKay's 328 representatives](https://users.cecs.anu.edu.au/~bdm/data/r55_42some.g6) are in `data/catalogue.g6`. The first record was checked as an additional control. [The 352,366 (4,5,24) graphs](https://users.cecs.anu.edu.au/~bdm/data/r45_24.g6) are in `upper/r45_24.g6`.
* [template.js](template.js) independently recovers 8,930 then 8,422 minority-edge witnesses, 206 occurrences of 132 patterns, and 540 clean and 7,052 one-defect completions of Q for zero fixed changes. This is the control from [Paper 41, Lemma 2](https://rstation.ai/problems/ramsey_5_5/papers/41). We did not replay that paper's full radius-19 search.

## Replaying the results

Use the project root as the current directory. Tests used Node 24.18, Python 3.12, Lean 4.8 with no Mathlib, and C++20 (MSVC 2022). Node and Python require no third-party packages. Compiled binaries and toolchains are excluded from the bundle. On Windows with Visual Studio 2022 Build Tools in the default location and the other executables on PATH, use PowerShell 7.

```powershell
.\replay.ps1 -Build
```

Use `-Python "path/to/python.exe" -Lean "path/to/lean.exe"` to select interpreters explicitly. If the checker is already compiled at `structure/four.exe`, omit `-Build`. The recorded [full run](replay.log) used a project-local copy of the [official Lean 4.8 Windows build](https://github.com/leanprover/lean4/releases/tag/v4.8.0) that was removed after checking. The transcript uses short names in place of machine-specific executable paths. A clean replay needs its own Lean installation. To recheck just the computational claims, run all the individual steps below except the Lean line.

```sh
node controls.js
node template.js
node controls.js structure/sharp.txt
python3 -B audit.py
lean Reduction.lean
(cd lower && node verify.cjs && node negative.cjs)
(cd structure && node check.js proof.json 5 && node challenge.js)
(cd structure && g++ -O3 -std=c++20 four.cpp -o four && ./four ../star.cert && node challenge-four.js)
node upper/scan.js
node upper/verify.js
node upper/join.js
node upper/check-join.js
```

The expected last result is 11 exclusions and 12 surviving witnesses. The negative tests deliberately submit three, six and five malformed certificates to the corresponding checkers. A timeout or solver failure is never counted as proof.

### Encoding and reconstruction

* `node controls.js dimacs 43 order43.cnf` emits a DIMACS instance into a new file. For i < j the variable is 1 + i + j(j−1)/2. Each five-set contributes a positive and a negative clause of width 10. The file has 903 variables and 1,925,196 clauses. The same command supports orders 5 through 46. The [audit](audit.py) creates temporary 42 and 43 instances in this folder, checks every literal against independently ordered pairs, evaluates the fixed matrices, and removes the temporary files. Allow 200 MB for the two files. The inputs are checked as assignments, without invoking a global SAT solver.
* [lower/README.md](lower/README.md) gives the Rust 1.97 generator and tabu commands. [structure/README.md](structure/README.md) gives the cyclic proof generator and describes the four-vertex replay. Proof trees are custom exhaustive case splits closed by unit conflicts or lower bounds on cost. They are not DRAT proofs of an unrestricted order.
* The **root** `four.cpp` generates the four-vertex row certificate and checks all extensions with cycle and internal edges as variables. Build it separately from **structure/four.cpp**, which verifies the rows and explicitly tries internal colours. Run `g++ -std=c++20 -O3 four.cpp -o generate` and `./generate fresh.log > fresh.cert` from the root, then `./structure/four fresh.cert`. For MSVC build from the root with `.\build.cmd` and run `.\four.exe fresh.log > fresh.cert` in PowerShell 7.4 or newer. Each certificate line contains a decimal missing-set mask followed by the sorted masks of candidate red contact sets, bit i representing label i. The generator log records the mask, row-search nodes, row count, attempted prefixes, feasible prefixes and residual decision calls. The independent cycle test accepted 0 of 23,525 final candidates. The row lists are checked by exhaustive regeneration. They are not standalone UNSAT proofs.
* [upper/README.md](upper/README.md) gives catalogue provenance and full regeneration commands. The two separate implementations check all indicated cases. In particular all 106,235 lower-density marked partners matching the 23 dense types are included.
* [Reduction.lean](Reduction.lean) formalizes the two-clause equivalence, restriction to an injectively indexed subfamily, the discarded-fibre argument, the modular offset and binary refutation given a sound conflict test. [Lean output](lean.log) shows the axiom dependencies. The enumerations and executable checkers are not formalized in Lean.
* Build the note with two passes of `pdflatex -interaction=nonstopmode -halt-on-error note.tex` from the root. All included TeX sections are relative to it. The two draft emails are kept separately from the replay ZIP.

The replay archive includes `SHA256SUMS` for its files. Use `sha256sum -c SHA256SUMS` at its extracted root on systems with GNU coreutils.
