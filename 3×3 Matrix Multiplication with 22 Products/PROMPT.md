# Research project — Can 3×3 matrices be multiplied with 22 scalar products?

Act as my computational mathematics research partner. Determine the exact tensor rank of 3×3 matrix multiplication over Q and over C. Start by deciding whether a 22-term decomposition exists. If we find one, keep pursuing the matching lower bound. State the field of each theorem and each witness.

## Phase 1 — Establish the frontier

Read the December proof of rank 23 over F₂ and Z, including which restrictions made exhaustive search possible. Check the current characteristic-zero bounds and recent numerical searches.

https://arxiv.org/html/2612.19539v1
https://arxiv.org/abs/2610.11823
https://arxiv.org/abs/2602.21797

## Phase 2 — Build an exact checker

Represent a candidate as T=Σᵣ aᵣ⊗bᵣ⊗cᵣ and check all 729 tensor entries exactly. Use Laderman's 23-term decomposition as a positive control and perturb one term as a negative control. Replay one manageable finite-field component from the December paper and document which ingredients apply in characteristic zero.

## Phase 3 — Pursue several routes

- Construct a witness. Search for a 22-term decomposition in defined sparse or symmetric families, then broaden those families based on failures. Use numerical optimization to scout and rational or algebraic reconstruction to produce candidates. Validate every recovered identity exactly. Try modular lifting at suitable primes as another discovery route, with a separate check over the claimed field.
- Exploit the mod-2 obstruction. Any hypothetical rational decomposition of length at most 22 must contain a summand with a negative 2-adic valuation, or the whole decomposition would reduce modulo 2. Derive the cancellation constraints on the lowest-valuation terms. Start with the case of exactly two summands of valuation −1 and all others integral. Seek a theorem excluding that denominator pattern or reducing it to a finite certified problem.
- Prove a lower bound. Look for rank or substitution constraints that hold over characteristic zero. Attack one explicitly defined symmetry or support family with exact elimination and a replayable certificate. In parallel, investigate whether the constraint can be extended to all decompositions.

## Phase 4 — Establish what we achieved

A 22-term identity lowers the upper bound over its coefficient field. An exact rank claim needs a matching lower bound. Record whether any obstruction applies to one search family, all rational decompositions, or all complex decompositions. State the exact identity established by any degeneration.

## Phase 5 — Verify, formalize, and prepare outreach

Start with exact Laderman verification and one substantive branch. Independently rebuild the checker, audit the algebra and field assumptions, and formalize a core lemma or verifier in Lean where feasible. Prepare a LaTeX manuscript or note and reproducible certificates. Draft an unsent email to Tejasvi Singh Tomar, Louis-Martin Rousseau, and Isaac Rudich if the result extends their lower-bound method.
