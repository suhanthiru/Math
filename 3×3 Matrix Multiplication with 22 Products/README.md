# Can 3 × 3 matrices be multiplied with 22 scalar products?

**Status on 16 December 2026**  
No 22-term identity was found or ruled out in general over ℚ or ℂ. The strongest reported interval located is **21 ≤ Rℂ ≤ Rℚ ≤ 23**. This project proves restrictions on possible solutions. It does not improve the unrestricted endpoints.

[Research note (PDF)](output/pdf/note.pdf) · [LaTeX source](note.tex) · [Unsent email](outreach.md) · [Original brief](PROMPT.md)

## Main results

| Scope | Result and evidence |
|---|---|
| ℤ, hence every field | [Laderman's 23 products](laderman.json) pass all 729 coefficients. [Lean](Laderman.lean) and two independent Python implementations agree. The single deliberate error changes just one entry. |
| Every field | A length ≤22 decomposition can have **at most 16 paired matrices in the reference span** for each of AB, BC and CA. Their images modulo that span must span at least two dimensions. This includes arbitrary output weights. [Proof](search/projection.tex) · [integer verifier](search/universal.py) · [12 row certificates](search/koszul.json) |
| Every field | Delete any one Laderman term and let every surviving scalar vary on its original support, even to zero. Up to four additional scalar positions across all 22 terms are still insufficient. [Branching proof](support.py) · [65,517-node replay](support.log) |
| ℚ and ℚ₂, exactly two nonintegral summands at 2 | At any common depth, length ≤22 forces length 22 and a binary tangent tensor W plus 20 ordinary terms. At most 16 of the latter can agree with a single tested reference scheme under a common symmetry. [Finite formula](collision.cnf) · [first lift and checked failure certificates](collision.py) · [catalogue audit](catalogue.py) |
| ℚ and ℚ₂, exactly three nonintegral summands at 2 | The polar sum reduces to rank ≤5, sharply. At length 21 all three leading points must coincide and some pole has depth at least three. [Detailed proof](three_poles.md) and Section 4 of the note. |
| Binary replay and comparison | [All 496 orbit counts and rows 7–9](finite/README.md). A specified two-input-direction restriction has ranks 14, 12, 9 over 𝔽₂, ℚ, ℂ respectively. |
| Search evidence only | [58 numerical starts and 174 reconstructions](search/README.md) over ℚ or ℚ(i). No full-target modular seeds over 𝔽₃, 𝔽₅ or 𝔽₇ in the tested families. A 22-term punctured target passed lifting and exact reconstruction. |

The two bounds involving 16 measure different things. The binary test compares full summands against a finite catalogue. The all-field test compares pairs against one linear span, even when the third factor varies. Neither bound implies that a general solution must meet a reference scheme.

## Replay

Work in this directory. Use Python 3.10+ with assertions enabled, Node.js 20+ for the finite replay, and a recent Rust compiler for the full census. No Python packages are needed for the proofs. Lean, NumPy and a TeX installation are only needed for the separate tasks described below.

```powershell
python verify.py
python verify.py --full
```

The first command checks the coefficient controls, finite table replay, both paired-matrix proofs, the collision formula and local tests, and reruns the tangent exclusions on the saved census. It verifies the digest of the support log. The second additionally rebuilds the verified binary records and compiles [overlap.rs](overlap.rs) in a temporary project subdirectory, compares the entire sorted six-subset census, and replays the support proof. [The full replay passed](replay.log), including regeneration of the six-subset counts and all support branches. Allow several minutes for the full run. On the project host the Python launcher used was `& "$HOME/.local/bin/python3.12.exe"`. The default Windows Store alias did not run.

```powershell
python checker.py laderman.json --terms 23
python checker.py laderman.json --terms 23 --mod 2
python independent.py
python support.py 4
python screen.py 6
python collision.py
lean Laderman.lean
```

The witness format is a JSON array of triples [a,b,c], each vector of length nine. All modes are row-major. The last vector contains output weights. Integer literals and quoted rationals such as "1/2" are supported. The primary checker tests all 729 coefficients. The independent implementation clears denominators and evaluates 81 pairs of matrix units. For a modular check each input scalar must be defined modulo the requested modulus. A term can have integral tensor entries even if one factor has poles. The independent checker reports the valuation of the entire summand.

Lean 4.12.0 accepted the four theorems in [Laderman.lean](Laderman.lean) by kernel reduction with no axiom dependencies. This proves the entry identities and controls for the embedded list. A Python test compares that list with the JSON. The other proofs and the external lower bounds were not formalized in this project.

## Reproducing the binary collision exclusion

1. [Kauers' public archive](https://www.algebra.uni-linz.ac.at/people/mkauers/333x23.tgz) is included as the original input. Its SHA-256 is `bfe79080120ab9eb55e04126d943df7b2c279544bf13ba623488a1f527ca1923`, matching the source cited by [Tomar](https://arxiv.org/html/2610.11823v3#S3). The data reader verifies the hash and reads files in memory. The archive uses trace coordinates, so c is transposed. For a failed record, take the supports of the three projections of the error, verify that their product equals the error, and add the unmatched factor to one term agreeing in the other two slots. All 1,920 repairs are rechecked. The input archive is unchanged.
2. Cancel any 17 matching products. For each six-subset of a verified 23-term scheme, its sum has rank six by the cited binary theorem. Every paired column list is independent by minimality. An expression as W plus three products would force factor rank at most five in all modes. [The Rust census](overlap.rs) prunes subsets having an independent mode. It tests the last column against previously generated spans whenever the prefix is independent. Byte i of a mode key is zero for an independent column, otherwise it gives the binary dependency on preceding independent columns including bit i itself. The three sorted keys and multiplicity form a row of [classes6.txt](classes6.txt). A key gives coordinates up to basis change, with no assumption that different keys describe different orbits.
3. [The slice test](screen.py) processes all 283,611 signatures representing 132,781,880 surviving subsets. It tests for the required simple matrices and tangent direction in the five-dimensional slice space or each possible one-dimensional extension. All fail. Inclusion of the actual W plus three separate singleton blocks is a positive control. A second audit reproduced the multiplicities by enumerating short dependencies and checked tangency via linearized two-by-two minors. The supplied replay uses the Rust and Python implementations.
4. For the unrestricted necessary binary equation, `python collision.py --cnf collision.cnf` writes DIMACS. A proposed assignment in DIMACS v-lines can be tested with `python collision.py --model solution.txt --depth 1`. The program rechecks the vector bits directly, ignoring auxiliary gate values. It checks linear lifting modulo 4 and returns either lifted vectors or an inconsistent subset of rows. The full Boolean instance remains unsolved. A solution at any finite precision would still need an exact identity over the claimed field.

## Experiments and sources

See [search/README.md](search/README.md) for the seeded NumPy experiments, exact reconstruction and odd-prime search. These runs are separate from the proof replay. Build the note from this directory with two passes of `pdflatex -output-directory=output/pdf note.tex` or an equivalent LaTeX engine.

* [Ivanov's all-field Lean statement](https://github.com/AIV5/mmrank21/blob/main/MMRank/PublicTheorem.lean), [proof outline](https://github.com/AIV5/mmrank21/blob/main/docs/PROOF_OVERVIEW.md), [Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-10-13-000009&version=1) and [successful verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/38306239835). The all-field lower bound 21 is a cited formal result. The older [Bläser lower bound](https://doi.org/10.1016/S0885-064X(02)00007-9) is 19.
* [Laderman's original upper bound](https://doi.org/10.1090/S0002-9904-1976-13988-2) and [Kauers' numbering and signs](https://www.algebra.uni-linz.ac.at/people/mkauers/publications/kauers19d.pdf#page=24).
* [December synthesis](https://arxiv.org/html/2612.19539v1) and [Tomar's detailed binary proof](https://arxiv.org/abs/2610.11823). The rank-23 result over 𝔽₂ and ℤ and the binary point bounds are external inputs. Only selected finite calculations were rerun.
* [Andreini et al., version 2](https://arxiv.org/html/2602.21797v2), especially Figure 6, for the different residual and weight behavior of real length-22 and length-23 searches.

No email was sent and the note makes no claim of priority.
