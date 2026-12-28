# A sufficient condition for four-person EFX₀ with any number of goods

[Download the draft and checks](EFX-additive-descent.zip) · [SHA-256](EFX-additive-descent.zip.sha256)

Choose one person. An **offer** is a bundle the other three can set aside while taking disjoint bundles for themselves. Each of the three must prefer their own share at least as much as any other bundle after any one item is removed from that bundle. Goods may remain unused. A **complete offer** admits such a division with nothing left over.

Suppose each person adds up positive item values and gives distinct totals to distinct subsets. The draft gives a sufficient condition for a complete EFX₀ allocation. For just one chooser, every offer leaving at least nine goods outside it must be worth at most as much as their favorite complete offer. The number of goods is unrestricted, but the condition may fail.

For zero values or ties, the condition must hold after a positive additive refinement that breaks ties and preserves every strict comparison. Any EFX₀ allocation under that refinement still works for the original preferences because a strict violation would survive refinement.

## Verification

Extract the archive and read `research/eight_additive.md` for the criterion and `research/descent9.md` for further restrictions on counterexamples. Run `python -I -S -B replay.py --jobs 2` from the extracted project directory. The offline checks cover the encoded finite deductions and controls. The written reductions, external inputs and hand proofs still require mathematical review.
