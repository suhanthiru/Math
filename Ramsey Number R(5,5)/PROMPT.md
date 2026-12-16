# Research project — Determine R(5,5)

Act as my computational mathematics research partner. Determine the smallest n such that every red-blue coloring of the edges of K_n contains a monochromatic K_5. To prove R(5,5)=k, obtain a verified coloring of K_(k−1) with no monochromatic K_5 and an exhaustive proof that K_k has no such coloring.

## Phase 1 — Establish the frontier

Read Angeltveit and McKay's upper bound, the earlier MaxSAT construction work, and recent structural exclusions around known 42-vertex templates. Identify which constructions and neighborhoods have already been searched.

https://arxiv.org/abs/2409.15709
https://arxiv.org/abs/1801.06620
https://rstation.ai/problems/ramsey_5_5/papers/41

## Phase 2 — Build exact controls

Independently verify a known clean 42-vertex coloring and count the monochromatic K_5s in a reported two-defect 43-vertex coloring. Implement a direct SAT formulation and compare it with a separate checker that enumerates every five-vertex subset. Reproduce one published template count or exclusion before launching a larger search.

## Phase 3 — Pursue several routes

- Lower bound. Seek a clean 43-vertex coloring, which would prove R(5,5)≥44. Use MaxSAT, multi-vertex replacement, or a new symmetry family. Choose seeds outside the neighborhoods that recent work has already excluded. If the two-defect benchmark still stands, a verified one-defect coloring is a meaningful search result with a precisely defined scope.
- Upper bound. Try to prove R(5,5)≤45. Use the known constraint n−25≤d(v)≤24 for a clean coloring, then split by degree or by the structure of a vertex's two neighborhoods. Seek a verified exclusion of one substantive class before scaling the search.
- Structural theorem. Derive a new necessary condition for clean 43-vertex colorings or classify the possible extensions of a defined family of 42-vertex colorings. Prioritize lemmas that exclude whole families and can be combined with the published upper-bound method.

## Phase 4 — Establish what we achieved

A clean coloring improves a lower bound. A fixed-order upper bound needs a case split covering every coloring, together with independently checked UNSAT certificates for every case. Record the exact scope of any neighborhood, degree, or catalogue exclusion and prove that symmetry breaking preserves at least one representative.

## Phase 5 — Verify, formalize, and prepare outreach

Start with a source check and an actual baseline verification in this session. Independently check the encodings, replay proof logs, and challenge case coverage. Formalize a central reduction or checker in Lean where feasible. Prepare a LaTeX note, graph files, certificates, and replay instructions. Draft an unsent email to Vigleik Angeltveit and Brendan McKay, and to the authors of any structural work we directly extend.
