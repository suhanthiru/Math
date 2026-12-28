# Four agents and up to ten indivisible goods

**Computer-assisted research draft.** The argument gives a complete EFX₀ allocation for up to ten goods when three agents have nonnegative additive values and the fourth has any monotone valuation. Monotonicity means that receiving more goods cannot lower the fourth agent’s utility. This allows preferences for combinations of goods that need not add up item by item.

Every good must be assigned. For every pair of agents, the first must value their own bundle at least as much as the second bundle after removing any single item, even an item they value at zero.

## How the proof works

Reserve a bundle for the fourth agent. The other three need holdings that pass all deletion tests, including comparisons with the reserved bundle. If they can do this, the reserved bundle is an offer. An offer is incomplete if every such assignment leaves something unassigned.

The argument uses [Li’s structural lemmas and complete-witness criterion](https://arxiv.org/pdf/2612.36871v1) and the [three-agent EFX theorem](https://arxiv.org/abs/2002.05119v3). For ten goods, an incomplete offer must contain two or three goods. The finite proofs treat these cases separately. They construct a partition from which the fourth agent can take a favorite bundle. The remaining three bundles can then be assigned to the additive agents. An alternative argument for triples uses a menu of offers.

The proof perturbs only the additive valuations, preserving strict comparisons. A violation at the original values would remain a violation after perturbation. The fourth agent’s valuation stays unchanged throughout.

## Check the finite arguments

Download the [proof notes, certificates and offline checker](EFX-ten-goods.zip) and [SHA-256 digest](EFX-ten-goods.zip.sha256). Extract the archive and run this from its EFX-ten-goods directory using Python 3.12.

    python -I -S -B replay.py --jobs 2

A clean extraction passed all 11 checks and controls, including 39 pair cases, 324 triple cases and 30 alternative menu targets. The checker verifies the finite deductions. The written reductions and cited theorems still require mathematical review. No peer review or priority is claimed. The unrestricted four-agent problem remains open here.
