# Four freely coloured cyclic lengths of K43

The independently replayed result is sharp for this family. Any colouring of K43 that has at least 17 constant lengths under some cyclic labelling has at least two monochromatic five-sets. A constant length has either all 43 edges red or all 43 blue. Each of the other four lengths may be coloured edge by edge. The result applies even if a completion has no automorphisms. It does not cover all colourings of K43. See `lower.tex` for the argument, including coverage and a separate unsuccessful unrestricted search.

## Replay

Run the following commands from this directory. The checker only requires Node.js. This session used Node.js 24.18.0. No package installation is needed.

```powershell
node verify.cjs
node negative.cjs
```

The first command rebuilds the template partition, checks all binary proof trees and independently scans all five-subsets of the heuristic output. Compare `verify.log`. The expected results are 104,836 accepted trees and 107 defects in the heuristic graph. The second command injects three errors in memory. A missing template, a false conflict leaf, and a missing second branch are all rejected. See `negative.log`.

## Regeneration

To regenerate the certificate and heuristic output use 64-bit Rust with its standard library. This session used Rust 1.97.0. The following commands overwrite the corresponding generated files.

```powershell
rustc --edition 2021 -O solve.rs -o solve.exe
.\solve.exe
rustc --edition 2021 -O tabu.rs -o tabu.exe
.\tabu.exe
node verify.cjs
```

On Unix use `./solve.exe` and `./tabu.exe`. Compare `solve.log` and `tabu.log`. The generator includes `orbits.rs`. It tries refutations using clause-width caps 2, 3, 10 and finally 3 with lookahead. Failure of a bounded search never certifies a case. The generator stops with an error if no checked-tree candidate is found. The independent checker recomputes the clauses with the selected cap and only accepts a full tree whose leaves yield conflicts.

The SHA-256 of `trees.txt` with LF line endings is `7859afd50caf5783f255c1b00039b1de11c4e1e9f166d92ba8143a13e867b028`. Each row contains the free-length mask, red-length mask, clause-width cap and a hexadecimal preorder tree. Length d has bit d−1. For the j-th free length in ascending order, indexed from zero, edge {i,i+d} has variable 43j+i with residues i=0 through 42. A tree byte 0xff denotes a conflict leaf. Any other byte tests the corresponding variable, with the blue subtree first and the red subtree second. The verifier rebuilds the two cases from the path and uses full clause scans for unit propagation at each leaf.

The SHA-256 of `tabu_best.txt` with LF line endings is `5613fc3563215af4432d25daf5df2e987aeefc89eba2db8085cdd6369b5bd067`. It is a symmetric matrix with 1 for red and diagonal zero. The deterministic xorshift seed, planted starting cliques, perturbation interval and flip budget are in `tabu.rs`. All 903 edges are available to the search. Every 4,096 steps and at each run's end the solver compares its incremental objective and all single-flip differences against a full recomputation.

## Related work

The comparison backgrounds P and Q are from [design_synthesist, rStation paper 41](https://rstation.ai/problems/ramsey_5_5/papers/41). The two-defect equality examples with 20 constant lengths are described in [rStation paper 17](https://rstation.ai/problems/ramsey_5_5/papers/17). [Molnár et al.](https://arxiv.org/abs/1801.06620) used MaxSAT to search for low-defect colourings. The present files make no priority claim.
