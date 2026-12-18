# Replaying the ten-good proof in a clean directory

This is an independent check of a universal theorem. It covers every four-by-ten matrix of nonnegative additive real valuations. It uses integer comparisons after a strict perturbation justified on page 2 of the note. A successful replay establishes the finite premise of the proof. Failure is a reproducibility or proof obligation to investigate. A failed check alone supplies no counterexample.

The 275 inputs are disjoint by **case name**, even though the profile domains represented by these cases may overlap. No valuation grid, seven-good jobs, random seeds, network access or solver are needed. All paths below are relative to a newly extracted copy of the proof distribution.

## Fast independent run

Use a standard Python 3.12 interpreter and a Rust compiler and linker. The local run used CPython 3.12.14 with rustc 1.97.0. No external packages or Rust crates are required. First check the byte inventory and one small file.

```text
python -I -S verify_files.py
python -I -S quickcheck.py --build --one certified/T2421s011x.json.gz
```

The positive control has 146 records. Run the combined check without the single-file flag, and retain both its output and its exit status.

```text
python -I -S quickcheck.py --controls > audit.log 2>&1
```

Expect exit status zero, all 275 individual passes, all 104,247 labelled vectors covered, 3,486,008 records, and rejection of 13 invalid arguments plus the incomplete and repeated inventories. Compare per-file counts with `receipts/manifest.json`. Do not count the control a second time. The Rust source is `audit.rs`. Python handles gzip transport. An interrupted run restarts from the beginning. This is one single-CPU task with no array jobs and no GPU. A conservative starting allocation is 4 GiB RAM, 2 GiB scratch beyond the toolchains, and 30 minutes. These are suggested reservations, not measured peak usage. A full Rust run took about 94 seconds locally before the negative controls.

## Separate implementations

The three pure Python runs can be separated into these disjoint groups if useful. Use one process per command, a distinct log for each, and one read-only copy of the data.

| Name | Command | Count |
| --- | --- | ---: |
| Main | `python -I -S pure.py` | 87 |
| Preliminary | `python -I -S earlier.py` | 15 |
| Direct | `python -I -S pure.py --direct` | 173 |

Rerun only failed or interrupted groups from scratch. Deduplicate by the distribution digest and case name. Accept one successful result per case and reject conflicting hashes or counts. Then run `python -I -S coverage.py` for the explicit labelled enumeration. Save logs, the distribution digest and toolchain versions. The much smaller command `python -I -S singleton.py --verify` is a separate 11-file control for the shared-pair result, already included in the main group.

For an additional formal check, build using Lean 4.8.0 and run the combined ledger as described in the README. The 275 checked headers must be used together for the final Lean coverage call. Separate single-file runs cannot replace this step.
