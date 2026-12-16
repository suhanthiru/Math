# Referee decision and verification guide

**Minor revision recommended.** I found no counterexample or defect in the main estimate or its attainment. The three most important edits are to justify the full domain of the objective, state endpoint conventions, and repeat the first-branch restriction in the proximal gap corollary. The original submission is unchanged. No one was contacted.

## What to read

| Reader's question | Shortest route |
|---|---|
| Does the theorem cover the actual conjecture? | [Source comparison](../referee/target.md), [Definition 1](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=5) and [Conjecture 3](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=22). Compare the expanded definitions in lines 1–102 and the proved types in lines 103 and 105 of the [first export](../referee/results/expanded.txt) and the [second export](../independent/results/types.txt). |
| What survived an adversarial reading? | [Referee report](../referee/report/referee.pdf), pages 2–10 for the proof and 11–13 for counterexamples to stronger claims and independent certificate checks. Page 14 maps formal coverage, page 15 covers the literature and page 16 lists proposed revisions. |
| What would the manuscript changes look like? | [Unapplied patch](../referee/report/clarifications.patch). It affects manuscript sources only. Run `git apply --check --whitespace=error referee/report/clarifications.patch` from the project root for a dry run. |
| Can the theorem be proved without the submitted Lean development? | [Second proof](../independent/note/verification.pdf), pages 1–11. Its [upper theorem](../independent/lean/DirectUpper.lean) and [attainment theorem](../independent/lean/Independent.lean) use the same two target definitions. No submitted code is imported. |
| Which interpolation tests are essential? | [Nonadjacent comparisons](../referee/report/locality.pdf) and pages 9, 12–17 of the [second proof](../independent/note/verification.pdf). These results concern deliberately weakened interpolation problems. None of their violating arrays is feasible in the original problem. |

## Findings that matter for publication

* The mathematical translation agrees for positive finite L, 0 ≤ μ < L, 0 ≤ h ≤ 2, R ≥ 0, with N updates of size h/L. The original formal theorem uses real differentiable objectives, iteration of a map and an attained maximum. THG begin with possibly infinite values. Closedness, convexity, the uniform bound for **all** pairs of supporting vectors and the given minimizer supply the domain and regularity argument. The review proves this conversion. The exact norm statement has no dimension or horizon cutoff. General sharpness requires positive dimension.
* At κ = μ/L = 0 the first fraction means 1/(1+Nh). For p = 1 − κh = 0 and N > 0 its continuous value is zero. With N = 0 the value is one. If p < 0, an odd power may make the printed first term negative. It cannot then specify a nonnegative breakpoint. The oscillatory example suffices. Equal curvature is an extension. When R = 0 or N = 0, all steps minimize the actual worst-case value.
* Corollary 7's residual result holds on the entire step interval. Its joint region and gap maximum inherit the first-branch hypothesis. Extrapolating the gap formula gives 27/638 at N = 1, λ = R = 1, δ = 1/3 and h = 8/5. A valid proximal example attains 27/350. The error is in the unqualified extrapolation. The main gradient claim is unaffected. See pages 12 and 17–18 of the report.
* The five largest apparent numerical violations all fail an interpolation test when their stored data are evaluated exactly. The underlying upper bound and the two attaining examples have independent proofs. No solver status is used as a certificate.
* The first report evaluates the submitted proof by converting its conclusion. The later second proof is a separate implementation from the same AI-assisted collaboration, with shared definitions and mathematical ideas. It gives a second verification of the main result. Neither report substitutes for human peer review or establishes publication priority. In particular, [Chikhi](https://arxiv.org/abs/2609.13765) addresses the optimal constant step for the convex problem, [Jones](https://github.com/JD-Jones-ASES/thg-gradient-curve/tree/134788107eb28be0459555383a482a350bc953a4) addresses the full convex curve, and the even-horizon reduction is explained on page 15. A claim of precedence for all cases would be inappropriate.

## Verify the files

From the project root the following read-only command uses only Python's standard library.

```text
python -B -I -S output/check_audit.py --workspace --streams
```

It verifies the exact ZIP files, all 359 payload hashes, the live files, five shared Lean sources, matching theorem definitions and the common byte prefix of the two uncompressed term streams. It does not execute archived code or type-check proofs. If using only a copy of this output directory, omit `--workspace`. To check just the ZIPs without downloading or keeping proof streams, omit `--streams` as well.

| Distribution | Purpose |
|---|---|
| [Submission under review](THG-Conjecture-3.zip) | The original manuscript, code, Lean and computational artifacts. |
| [Referee package](THG-referee-audit.zip) and [frozen terms](THG-referee-proof.ndjson.gz) | [Instructions](../referee/README.md). The main external check covers 73 named results and 28,305 declarations. There is a separate isolated check of additional results. |
| [Independent proof](THG-independent.zip) and [frozen terms](THG-independent-proof.ndjson.gz) | [Instructions](../independent/README.md). The external check covers 72 named results and 27,568 declarations. The archive includes the 12 polynomial coefficient tables for the supplementary deletion argument. |

The proof streams can be replayed with Python and the pinned Nanoda executable without rebuilding Lean. Both replays allow only `propext`, `Classical.choice` and `Quot.sound` as axioms. The archives include the source build instructions as well. Counts overlap, and the additional analytic results have different scopes of formal coverage. Do not add declaration counts or describe all the appendices as Lean-verified.
