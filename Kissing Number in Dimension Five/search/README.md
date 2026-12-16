# Insertion experiments and an overlap obstruction

The numerical search failed to produce a kissing configuration of 41 points. The separate exact argument rules out any such configuration sharing 36 or more points with an isometric copy of any of the four starting codes. It gives no general bound below 43. No priority claim is intended.

## Exact computation

From the project directory run each implementation separately.

```powershell
node .\search\vertices.mjs
.\.venv\Scripts\python.exe .\search\check.py
```

The [proof](overlap.tex) includes the reduction, covering test, integer bounds and counts. Both implementations generate the four codes from the descriptions in [Cohn and Rajagopal, Section 2](https://arxiv.org/abs/2412.00937). Both enumerate all 658,008 choices of five active constraints per seed. Neither relies on the numerical search or the other's output. The JS implementation uses nested cofactor expansions with exact integer inputs and BigInt clipping. The Python implementation uses signed permutation sums in NumPy, then Python integers. JavaScript writes [vertices.json](vertices.json). Its book array is indexed by number of violated seed inequalities, 0 through 4. The nonsingular field counts bases with multiplicity, peakFraction is the largest squared norm divided by 200 among the solutions (empty if none), and exceptional counts distinct solutions at or outside the sphere that are not seed points. [overlap.log](overlap.log) records the Python run.

For empty deletion sets the largest squared radius divided by 200 is exactly 5/8. Thus every unit vector has dot product at least √(2/5) with some seed point. For one or two deletions, all candidates on the sphere belong to the original seed. Each of the 400 remaining exceptional three-deletion sets is covered by a single cap of capacity three. For four deletions, 14,824 cases use one cap of capacity four and 240 use three caps of capacities 1, 1 and 2. All other deletion sets of size ≤4 have no nonseed candidates.

## Numerical experiment

```powershell
node .\search\run.mjs 64
node .\search\contacts.mjs
.\.venv\Scripts\python.exe .\search\audit.py
```

The two Node commands regenerate the result files, overwriting the saved runs. The audit reads the saved files directly. Tested with Node 24.18.0, Python 3.12.14 and NumPy 2.5.5. Only the Python overlap checker needs NumPy. Floating-point trajectories can vary by platform.

- Each seed starts 64 trials. The first adds the all-negative diagonal direction. Other trials choose the least crowded of 1, 24 or 256 random directions and perturb every row. A deterministic linear congruential generator starts at 3501247.
- L-BFGS acts on all 205 ambient variables, normalizing each row before evaluating the objective. Most trials first minimize half the sum of squared positive excesses above 1/2. One in four begins with a smooth maximum at inverse temperature 21. All then use log-sum-exp on the 820 inner products, increasing inverse temperature from 70 through 9000. Four starts per seed selected by score with a separation filter of 10⁻⁷ receive further iterations up to 10⁹. These scores do not identify isometry classes.
- The best candidate has 155 near contacts within 10⁻⁶ of its maximum. Each new run pulls one of those pairs apart, adds a small perturbation to every row and reoptimizes freely. Five selected runs receive the longer schedule. No material improvement resulted.
- [insertions.json](insertions.json) and [contacts.json](contacts.json) give short-run maxima and the final polished coordinates. For example, the first entry of `insertions[0].final` gives the best retained D₅ trial.
- [audit.py](audit.py) reads decimal coordinates as rationals, scales each row to integers and uses squared comparisons with the exact normalization factors. Every retained polished code violates the 1/2 bound. In the best D₅ trial, 180 pairs exceed 1/2, and the maximum is in [0.515565649398, 0.515565649399). The best contact run falls in the same interval. For context the [spherical code table](https://spherical-codes.org/) lists Kevin Li's 2026 value 0.514705973641 for 41 points in dimension five, also above 1/2. The associated data set is [Henry Cohn, Table of spherical codes, DSpace@MIT](https://dspace.mit.edu/handle/1721.1/153543).

The numerical search considers coordinated changes of arbitrary size. The exact exclusion concerns configurations retaining seed points exactly, after an optional common rotation or reflection.

