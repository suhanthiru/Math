# Minimum own-colour codegrees at orders 43 through 45

Run these four checks in PowerShell from the project root. All use only built-in Node.js modules, tested with Node 24.18.0. They read files relative to their own directory.

```powershell
node .\upper\scan.js
node .\upper\verify.js
node .\upper\join.js
node .\upper\check-join.js
```

The first command rescans the catalogue and compares all four census outputs byte for byte. The second checks every positive and negative case with another enumeration and verifies the reported seven-vertex types by expanding all their permutations. The last two compare marked links and verify their compatibility independently. The key output lines are

```text
Verified 352366 catalogue lines, 86346 dense subsets, 106235 partner subsets and 23 unlabelled seven-vertex types.
Independently checked 11 exclusions and 12 surviving witnesses.
```

To recreate the outputs in place, run `node .\upper\scan.js --generate` and `node .\upper\join.js --generate` before the checks. The included [McKay catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) is the published list of 352,366 graph6 records for R(4,5,24). To recover a missing copy, use

```powershell
Invoke-WebRequest -Uri 'https://users.cecs.anu.edu.au/~bdm/data/r45_24.g6' -OutFile '.\upper\r45_24.g6'
Get-FileHash -LiteralPath '.\upper\r45_24.g6' -Algorithm SHA256
```

Its unmodified SHA-256 is `83ca4028f206b2fa4315ef219b8c2c57c7835209673dd8183d8fb4353bd4fdd0`. Keep the catalogue and the CSV/JSON outputs in LF format.

The colouring convention for the catalogue has edges blue. For every record, the programs find **every** induced 17-subset free of red and blue fours. Census completeness is a published input from [Angeltveit and McKay, Theorem 2.1](https://arxiv.org/abs/1703.08768). The programs do not rebuild the census. For the two-vertex reduction, see `upper.tex`.

* `subsets.csv` records the zero-based graph6 line, blue edge count, hexadecimal bitmask of the complementary seven-set L (least significant bit for vertex 0), and its canonical red adjacency rows separated by slashes. It includes the selected subsets at 124 or more blue edges. Each selected subset counts once within its labelled catalogue representative. There is no quotient by its automorphisms.
* `partners.csv` uses the same format for lower-density records matching one of the 23 types in the dense catalogue.
* `join.json` lists all types with one-based indices into the data rows of `shapes.csv`. A null witness means no pair of marked links supports both the vertex and pair inequalities of the note. A witness lists the two zero-based records and respective seven-set masks in alternating order, then the permutation mapping positions of the first seven-set in ascending label order to positions of the second. The test allows repeated marked records. It drops constraints from the common red neighbours and all edges crossing the private sets.
* `shapes.csv` gives multiplicities by canonical type and exact blue edge count. The canonical representative minimizes the row-major adjacency word among vertex orders of nondecreasing red degree. Sorting by degree and allowing every tie order preserves an isomorphism-invariant representative.
* `summary.json` gives triples of total catalogue records, records admitting at least one selected subset, and total selected subsets at each blue edge count. Its second field counts distinct seven-vertex types over all eligible records at or above each threshold.

The checks are finite enumerations plus the cut identity in the note. They do not solve any full-order SAT instance. Surviving types need not admit a clean host. The branch with an interior red degree at every vertex, for instance, cannot even attain the minimum codegree addressed here.

