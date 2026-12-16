# Six-colour template certificate

From the project directory, use Node.js with no package installation. Tested with Node.js 24.18.0.

```powershell
node split/check.cjs
python -I -B split/classify.py
node split/tests.cjs
```

The first command verifies the cone proofs and coverage. The second verifies the mixed cubic tests and classifies the surviving equality cases. The third checks deliberate damage and brute-forces all templates through four colours. See theorem.tex and classification.tex for the proofs over real weights.

To regenerate the certificate, run `node split/search.cjs`, then repeat both checks. The generator overwrites `split/cones.txt.gz`. The checker has no generator dependencies and also accepts a file path as its argument or a dash for a gzipped stream on standard input.

## Record format

The decompressed file is ASCII, one record per line, with four fields separated by spaces.

| Field | Meaning |
| --- | --- |
| n | Number of colours, from 1 to 6 |
| d | Decimal bitmask of arcs for repeated-colour types, in lexicographic order of ordered pairs (i,j) with i different from j |
| e | Decimal bitmask of rainbow triples in colexicographic order |
| proof | Standard Base64 encoding of the byte sequence below |

All indices start at zero. For pairs and triples in colexicographic order, compare the largest elements first, then the next largest, and so on. The least significant bit represents the first item.

A record beginning with byte 255 contains three anchor indices followed by one group label per colour. The checker verifies a directed cycle with the rainbow type, one anchor per group, and the three-anchor lemma's inequalities.

Every other record represents a binary tree in preorder. Write p for an unordered pair index, and i for a colour or ray index.

| Byte | Instruction |
| --- | --- |
| p | Split on pair p. In the first child replace the smaller indexed ray by the sum of both, in the second replace the larger. |
| 32+p | Check the curvature leaf for pair p. |
| 64+i | Check the degree leaf with the i-th standard basis vector. |
| 96+i | Check the degree leaf with the i-th current ray. |

Degree checks include strict positivity on the diagonal. At an equality point this forces either an anchor record or a flat direction. Both allow the reduction to balanced cyclic cores proved in the note.

## Coverage

The search fixes directed arcs first and branches on omitted rainbow triples. The checker instead fixes each possible set of rainbow triples up to relabelling, enumerates maximal compatible sets of arcs, and tests whether further rainbow edges could be added. It verifies that precisely these maximal arc sets occur among all relabellings of valid proofs over the same rainbow orbit. The record count can include isomorphic copies.

