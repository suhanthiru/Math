# Research project — EFX for four additive agents

Act as my computational mathematics research partner. Determine whether four agents with additive, nonnegative valuations always admit a complete EFX allocation of indivisible goods.

Use the strong convention EFX₀. For every pair of agents i,j and every good g in j's bundle, i must value its own bundle at least as much as j's bundle after removing g. For a disproof, aim for strictly positive rational valuations so the witness also addresses the convention that tests only positively valued goods.

## Phase 1 — Establish the frontier

Read Alkassar, Fouz, and Mehlhorn's nine-good proof and Atashbar's proof for up to 15 goods of at most three types. Check newer work before selecting a target.

https://arxiv.org/html/2608.08590v1
https://hexagonmath.org/2612.00537v1
https://github.com/tatashbar/efx-three-types-of-goods

## Phase 2 — Reproduce an exact baseline

Implement a checker that evaluates every EFX inequality in rational arithmetic. Replay a named nine-good valuation region and one three-type certificate. Check the handling of ties, zero values, and empty bundles. Show that distinct assignable favorite goods reduce to a smaller EFX instance by giving each agent their favorite and then allocating the remaining goods. Use that reduction to focus the ten-good work on shared favorites.

## Phase 3 — Pursue several routes

- Counterexample search. Work on ten arbitrary goods. Ask an exact linear SMT solver for a candidate valuation profile. Search for an EFX allocation at that profile. Whenever one exists, add a constraint requiring that allocation to fail in the next profile. A surviving profile must be independently checked against every complete allocation, with any symmetry reduction proved.
- Finite proof. Pick a precisely defined ten-good region with shared favorites and certify that every profile in it has an EFX allocation. Work toward a complete region split. Look for an allocation lemma that covers several regions at once.
- Three-type extension. Reuse Atashbar's method for 16 goods of at most three types. Prove a sharp result for a family of multiplicities if a full 16-good sweep stalls. Investigate which branches admit the same allocation argument for arbitrarily many copies.

## Phase 4 — Establish what we achieved

One exact positive-valued counterexample settles the four-agent question negatively. A ten-good proof, a new covered region, or a theorem on three-type multiplicities is a scoped contribution. Give the precise statement and coverage proof.

## Phase 5 — Verify, formalize, and prepare outreach

Begin with an actual replay or a proved reduction in this session. Independently check the strongest result, try to break each assumption, formalize the central lemma or checker in Lean where feasible, and prepare a LaTeX note with reproducible artifacts. Draft an unsent email to Alkassar, Fouz, and Mehlhorn, or to Atashbar for the three-type result. Lead with what the result adds to their paper.
