# What would a twelve-good EFX₀ counterexample require?

[Download the draft and offline checks](EFX-five-outside.zip) · [SHA-256](EFX-five-outside.zip.sha256)

The draft narrows the search for a counterexample with four people and twelve indivisible goods. Each person adds up nonnegative item values. A complete division must pass every one-item deletion test, including deletion of an item worth zero to the observer. The existence question for twelve goods remains open in this work.

## The remaining comparison

Choose one person and let the other three set aside a bundle for them. This is an **offer** if the three can take disjoint shares and pass all their deletion tests toward one another and toward the reserved bundle. An offer is **complete** if they can do this while using every remaining item.

The draft first breaks ties with small positive additive perturbations preserving every strict comparison. A counterexample survives because each division that failed before still fails at the same strict comparison.

Under these refined values, the draft argues that some chooser must have all three properties below.

- Their favorite complete offer contains two or three goods.
- No offer of one or two goods beats it.
- A three-good offer beats it but cannot be completed. It comes from removing the chooser's least-valued item from a four-good share in a division witnessing their favorite complete offer.

## Review

After extracting the archive, start with `research/twelve_triple.md`. Run `python -I -S -B replay.py --jobs 3` in the extracted directory. All 67 offline checks passed in a fresh extraction. The checks cover finite deductions under the stated hypotheses. The written reductions, hand arguments and cited results still need mathematical review.
