# Research project — Determine the kissing number in dimension five

Act as my computational mathematics research partner. Determine the largest number of unit vectors in R⁵ that can have all pairwise inner products at most 1/2. The expected answer is 40. Pursue both a proof of the upper bound 40 and a construction of at least 41 vectors. If the latter succeeds, continue toward the exact value.

## Phase 1 — Establish the frontier

Read the known 40-point constructions, Tomar's exact-certificate upper bound of 43, and Nyam-Osor's restriction on antipodal pairs. Check for newer improvements and record the kernel-positivity assumptions of each certificate.

https://cohn.mit.edu/kissing-numbers/
https://arxiv.org/abs/2412.00937
https://hexagonmath.org/2611.00376v1
https://github.com/tejasvi/kissing-numbers-lasserre/tree/v3
https://aixiv.online/abs/2611.01607

## Phase 2 — Build exact controls

Verify the D₅ root configuration and a second non-isometric 40-point configuration. Build a separate checker for coordinates or Gram matrices. A Gram certificate must have unit diagonal, off-diagonal entries at most 1/2, positive semidefiniteness, and rank at most five. Replay one published SDP certificate component and verify the corresponding kernel.

## Phase 3 — Pursue several routes

- Construction. Use several inequivalent 40-point seeds. Allow coordinated motion of the existing points and the proposed 41st point. Explore contact graphs or symmetry classes suggested by the best candidates. Reconstruct promising configurations using exact algebraic arithmetic or certified enclosures.
- Conditional exclusion. Try to rule out a 43-point configuration with exactly five antipodal pairs, the next case after the published exclusion of six or more. Reuse the paired/unpaired three-point formulation and add an exact constraint tailored to that case. A certified exclusion would strengthen the published theorem.
- Universal upper bound. Reproduce the strongest applicable certificate, then look for a bound strictly below 43, which would imply at most 42 points. Check known limits of fixed-degree relaxations before paying for another SDP solve. Seek a new symmetry reduction, stronger constraints, or an exact proof about the capability of a specified relaxation.

## Phase 4 — Establish what we achieved

An exact 41-point configuration disproves the proposed value 40. A universal upper bound of 42 advances the integer frontier. A five-antipodal-pair exclusion adds a structural theorem for possible 43-point configurations. State the conclusion corresponding to the certificate we actually obtain.

## Phase 5 — Verify, formalize, and prepare outreach

Verify a 40-point seed in the first session and start one new branch. Independently replay every strict inequality, kernel assumption, and certificate check. Formalize a central lemma or verifier in Lean where feasible. Prepare a LaTeX note and reproducible artifacts. Draft an unsent email to Tomar for upper-bound work, Nyam-Osor for the antipodal result, or Cohn and Rajagopal for a construction.
