# Exact baseline and ten-good certificate

Run these commands from the EFX directory. The replay used Python 3.12, Z3 5.5.0 and cvc5 1.5.0.

```powershell
.venv\Scripts\python.exe -X utf8 baseline.py
.venv\Scripts\python.exe -X utf8 baseline\paired_cover.py --solver z3
.venv\Scripts\python.exe -X utf8 baseline\paired_cover.py --solver cvc5
```

The corresponding transcripts are [replay.txt](replay.txt), [paired_replay.txt](paired_replay.txt) and [paired_cv.txt](paired_cv.txt). Omit `--solver` to run both solvers.

## Rational checker and allocation lookup

Use `from baseline import margins, is_efx0, lift_favorites, paired_allocation` in the EFX directory. A valuation profile is a rectangular sequence with one row per agent and one column per good. Use integers, decimal or rational strings, or Python Fractions. All indices start at zero. An allocation has one sequence of good indices per agent. The checker rejects incomplete partitions. The dictionary `margins(v, allocation)` contains own value minus trimmed target for each triple (agent, target owner, removed good). Empty targets contribute no tests.

```python
from baseline import paired_allocation, is_efx0

v = [[15, 9, 4, 3, 2, 1, 5, 1, 6, 7],
     [12, 3, 3, 5, 7, 1, 8, 4, 1, 1],
     [ 3, 4, 1, 2, 5, 7, 1, 9, 0, 1],
     [ 4, 1, 3, 5, 6, 3, 2, 0, 7, 2]]
a = paired_allocation(v)
assert a is not None and is_efx0(v, a)
```

The lookup tests all eligible ties until it finds a labeling, then reads at most 170 candidate allocations. It handles seven through ten goods by appending zero goods up to ten, then deleting them. Removing these dummies leaves every value unchanged, and all remaining tests already held. A return value of `None` means this profile is outside the paired region. The lookup and exact checker need only the standard library.

## Nine-good replay

[Alkassar, Fouz and Mehlhorn](https://arxiv.org/html/2608.08590v1) define weak prefix regions in Section 4. We reconstruct their subregion with first choices (0,7,8), second choices (6,5,4), agent 1's third choice 1, and agent 0 sorted. We use our own cover of two allocations. This does not rerun the authors' archived corpus. Section 7's two profiles in the shared-top, shared-second cube are separately replayed over every ownership map. Their integer numerators retain all comparisons exactly.

Here is a direct proof for the subregion, including its ten-good analogue. Give agent 2 goods 7,5,3 and agent 3 goods 8,4 plus good 9 if present. Both agents own their two highest goods, and all targets trim to at most two. If agent 0 values the pair 1,2 at least as highly as good 0, give that pair to 0 and goods 0,6 to 1. Agent 0 can cover any pair outside good 0 and any singleton. Agent 1 owns a top pair. Otherwise give good 0 alone to agent 0 and goods 6,1,2 to 1. Agent 0 covers every pair outside 0. Agent 1 owns the two best goods outside 0, and removing the singleton leaves nothing. The solver tests both sides of this rule and finds failures of each fixed allocation alone.

## Ten-good coverage

Suppose four agents have ordered top pairs (x,a), (x,b), (c,d), (e,f) with seven distinct goods. The weak ranks allow any order among ties. Relabel the agents as listed, the goods (x,a,b,c,d,e,f) as (0,1,6,7,5,8,4), and the remaining three arbitrarily as (2,3,9). This bijection preserves each inequality. No other ranking is assumed.

[tenpaired.json](tenpaired.json) lists complete allocations as ten-digit strings. Digit g is the owner of good g. The family was discovered by counterexample-guided search and then reduced by extracting unsatisfiable cores. Only the final list is needed for verification. The replay builds the conjunction, over all 170 strings, of the claim that the string fails at least one of its 30 inequalities between distinct agents. Each disjunct is strict. The native cvc5 implementation compares the value of the entire target against the own value plus the removed value. The Z3 implementation sums the trimmed target directly and uses a gap of at least one. For the latter, if a profile falsified every allocation, choose one positive gap per allocation. Scaling every valuation by the reciprocal of the smallest chosen gap preserves nonnegativity and all weak ranks and makes each chosen gap at least one. The converse is immediate. Both exact real-arithmetic solvers return UNSAT. This proof relies on the solvers' verdicts.

For the region count sort agent 0's goods first and the other agents' ordered pairs lexicographically. Among regions with a repeated chosen top, the three remaining top labels can all agree, exactly two can agree, or they can be distinct with one equal to 0. The counts are 10·165, 90·45·9 and 36·9³. Of those 64,344 names, a shared top 0 with seven distinct goods uses 28·6·5·4 names, and a shared nonzero top uses 8·7·15·4 names. Together they give 6,720. These are counts of named regions. Ties can put a profile in several regions and the counts have no probabilistic interpretation.

The negative control uses four identical rows (1,10,1,1,1,1,1,1,1,1). Every stored string bundles good 1 with another good. Removing the other good leaves a target worth at least 10 to any of the other agents, who own at most 9. This disproves extending the fixed list to arbitrary labels. It does not disprove EFX.
