# An exact audit and two four-point inequalities

## Reproduction

Run from the project root with Python 3.10 or newer. The exact checks use only the standard library.

```powershell
python -B universal/block.py
python -B universal/zones.py 18
python -B universal/rezones.py 18
python -B universal/lean_table.py
python -B universal/cuts.py
python -B universal/recut.py
```

Omitting `18` checks just the degree-14 collection needed for Tomar. `audit.tex` is the mathematical note. `explore.py` and `rooted.py` are optional NumPy searches and contribute no proof. The first looks at polynomials of one additional inner product. The second allows both legs from each extra point to a distinguished pair. A negative direction almost antisymmetric under swapping those legs suggested testing the scalar family in the note.

## Data and provenance

* Tejasvi S. Tomar, [v3 release](https://github.com/tejasvi/kissing-numbers-lasserre/releases/tag/v3) and [supplement](https://doi.org/10.5281/zenodo.24093810), 2026, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). `zonal_5.tgz` is unchanged and checked against the release SHA-256. The compressed proof is 1,003,556,801 bytes. `proof_part.tgz` contains only bytes 0 through 1,048,575, and `proof_cont.part` only bytes 1,048,576 through 7,340,031. These unmodified ranges contain the complete first member after the directory, `proofs/5_43/dense_0_0.txt`. The concatenation is intentionally a prefix, unsuitable for a full gzip integrity check. `block.py` checks the locally recorded hashes for this prefix and the complete matrix member. To authenticate the whole archive against the release hash as well, run `python -B universal/block.py path/to/proof_5_43.tgz` with a separately obtained complete copy. That optional full-file path was not run here.
* Uchral Nyam-Osor, [fixed-kernel witnesses](https://zenodo.org/records/24575492), November 2026. `witness_16_16.json` and `zonalstore_5.sha256` are unchanged copies validated against the supplement's `SHA256SUMS`. The second zonal audit checked all 1,115 individual hashes against Tomar's data. Each atom uses upper-triangular entries in row-major order, scaled by 2^40. The weights and singleton mass use a common 2^64 denominator which cancels for our per-point evaluations.
* For a new download, use the release assets [zonal_5.tgz](https://github.com/tejasvi/kissing-numbers-lasserre/releases/download/v3/zonal_5.tgz) and [proof_5_43.tgz](https://github.com/tejasvi/kissing-numbers-lasserre/releases/download/v3/proof_5_43.tgz) with HTTP ranges as specified above for the latter. The other two files are [witness_16_16.json](https://zenodo.org/records/24575492/files/witness_16_16.json) and [zonalstore_5.sha256](https://zenodo.org/records/24575492/files/zonalstore_5.sha256).

## Replayed results

1. `block.py` checks exact symmetry and all 13 positive leading minors of a lower matrix enclosure via Bareiss elimination. The final determinant of that integer enclosure has 1,532 bits. It independently recomputes a decimal enclosure and performs reverse Schur elimination with 13 positive rational pivots. Both use integer arithmetic for the actual inequalities. The (empty, empty) entry is 4399/100, strictly between 43 and 44. The corresponding zonal polynomial is 1, so the trivial representation is a Gram kernel on the features indexed by subset size and powers of the pair inner product. Any common real basis change by congruence preserves this conclusion.
2. The degree-14 projection check covered 490 polynomials in 60 partitions with 22,622 terms and 70,724 tests after parity filtering. Through degree 18 it covered 1,115 polynomials in 95 partitions with 106,385 terms and 403,739 tests. Two distinct moment algorithms passed. The scope is the mathematical table under the [de Laat, Leijenhorst and de Muinck Keizer convention](https://arxiv.org/abs/2404.18794), including singleton and degenerate pair arguments. A separate source-level comparison matched all 490 entries in the degree-14 Lean table.
3. The independent atom evaluations in `cuts.py` and `recut.py` verified the degree-seven multiplier's strict negative value, all seven positive leading minors proving minimality, and the exact negative contact-star value in `audit.tex`. They evaluate the given list, without assuming that the original Lasserre blocks are positive definite.
4. [Nyam-Osor](https://aixiv.online/abs/2611.03159) reports that the unaugmented pointwise relaxation has exact primal lower bounds greater than 44 at (8,8), (10,10), (14,14) and greater than 43 at (16,16). The last reported witness has mass 23911799493357/2^39. On that reported feasibility, the cuts strictly shrink the set of admissible lists at (16,16), including for a fixed sum-of-squares degree. They do not prove that the optimum decreases. The published obstruction does not cover Tomar's (14,20) kernel. No new large-scale solve was made here.
5. [Tomar's paper](https://github.com/tejasvi/kissing-numbers-lasserre/blob/v3/paper/main.tex) reports a numerical dual value of 43.8154 at (14,20,20) and the rigorous target 43.99. The full verification reported about 410 GB peak memory and 23 hours for the four-point identity alone. The other blocks, multipliers, all four union-size identities and the Lean builds were not replayed here. This audit does not independently reprove the universal upper bound.

## Cross-check against Tomar's v3 sources

`lean_prefix.bin` contains unmodified compressed bytes 0 through 1,048,575 of Tomar's [v3 Lean archive](https://github.com/tejasvi/kissing-numbers-lasserre/releases/download/v3/lean_proofs.tar.gz), under the same CC BY 4.0 attribution above. The local prefix digest in `lean_table.py` records these bytes, without authenticating the full 1.98 GB archive. They contain all six relevant complete Lean source files. The checker regenerates the source declarations from the checked files and matches every exponent, numerator, denominator and key assignment in `Cos13Core/ZonalData5x14.lean` after removing the one-line comments. It checks that `Cos13Core/Cfg543.lean` uses this table at degrees 14 and 20.

Manual comparison of the definitions in the downloaded source gave the following conventions.

* `Cos13Core/Comb.lean` selects partitions of size at most 14 except equal odd parts. If the parts are (a,b), allowed indices i run from 0 to a−b with b+i even. Pair powers run from 0 through floor((20−a−b)/2). Singletons retain only b=i=power=0. The empty list retains only the trivial index, listed first. This gives 1+1+11=13 trivial-block rows.
* In `Cos13/V2/Statement.lean`, `ipsPts` duplicates a singleton and orders the cross-products x₁y₁, x₁y₂, x₂y₁, x₂y₂. The dots between vectors are implicit here. The first two arguments are the within-list inner products. In `zhat` their integer powers multiply `evalZonal`. The empty case affects only the constant polynomial.
* In `Cos13/Statement.lean`, `evalZonal` orders the **transformed** cross-products of the sum and difference columns as 11, 21, 12, 22. With exponent vector (u,v,w,x), the deficits are a−i−u−w, b+i−v−x, a−j−u−v, b+j−w−x. The halves are the powers of the squared column lengths. If the left index is smaller it swaps sides, interchanging the middle cross-products. `Cos13Core/Zonal.lean` looks up the resulting (a,b,i,j) key. Both exact checkers verify the relevant parity and nonnegative deficits. No truncated subtraction or division can change these exponents.

This identifies the mathematical kernels in the hypothesis `ZonalPSD 5 cfg543`. No Lean compilation or proof of that hypothesis inside Lean was performed here.

## Exact Haar moment computations

Take the first two columns u and v of a Haar orthogonal 5 by 5 matrix. The four variables in column-major order are u1, u2, v1, v2. Independent sign changes of rows and columns annihilate any moment with an odd row or column sum.

### Pairings in the perpendicular space

In `zones.py`, condition on u. Then v is uniform on the unit sphere of the four-dimensional perpendicular space. Put P = I − uuᵀ. For an even number 2m of linear coordinate factors the conditional moment is the sum, over pairings, of products of P entries divided by 4·6·…·(4+2m−2). This follows by writing a standard Gaussian in that space as radius times an independent uniform direction, expanding its exponential generating function exp(tᵀPt/2) and dividing by the radial moment. For c factors v1 and d factors v2, k mixed pairs leave p=(c−k)/2 and q=(d−k)/2 pure pairs. The pairing count equals c! d! / (2^(p+q) p! q! k!). Expand P11=1−u1², P22=1−u2², P12=−u1u2. The remaining even sphere moments E[u1^a u2^b] equal (a−1)!!(b−1)!! divided by 5·7·…·(5+a+b−2), by the same Gaussian calculation. Empty products equal one.

### Left rotation recurrence

In `rezones.py`, let M(a,b,c,d) be the moment in the stated order. For the infinitesimal rotation operators D in all ten row planes of a Haar matrix U, invariance gives E[D f] = 0. Direct differentiation gives

```text
sum_D D² U_ij = −4 U_ij
sum_D (D U_ij)(D U_kl) = delta_ik delta_jl − U_kj U_il.
```

Apply these to the expectation of the derivative of (D U11) times the monomial with the first power reduced by one. When a > 0,

```text
(3+a+b+c) M(a,b,c,d)
 = (a−1) M(a−2,b,c,d) − d M(a−1,b+1,c+1,d−1).
```

Omit terms with zero multipliers. When a=0 and d>0 simultaneously swap the rows and columns to move d into the first position. For a=d=0, odd b or c gives zero. Otherwise, fixing u1 makes u2 and v1 conditionally independent with the same law as sqrt(1−u1²) times a first coordinate on the unit sphere in dimension four. Indeed the conditional law of v1 given all of u depends only on u1. Thus multiply the two one-coordinate moments by E[(1−u1²)^((b+c)/2)], the product of (4+2i)/(5+2i) over 0 ≤ i < (b+c)/2, from the beta integral. These steps give all required rational moments without using the first checker.

Both checkers multiply moments by 42! to simplify subsequent arithmetic and test integrality on every value used. Both test exact nonnegativity of the row and column exponent gaps after homogenization, as well as the leading Gram kernel. Their leading-term checks use, respectively, overlap counts and extraction in a product of binomials.

## Sign convention for use in an SDP

For each nonempty union A, add the same nonnegative scalar times the local triple or four-point polynomial to the left of Tomar's inequality. In a primal witness this requires a nonnegative sum of the polynomial over all atoms. The multiplier degree is seven and the largest total degree is nine. For an exploratory extension, one can replace the scalar by a positive semidefinite matrix in a basis of edge polynomials. Even a single fixed scalar cut suffices to separate the cited data. It may become redundant in a stronger relaxation or after imposing exact fixed-size identities.

