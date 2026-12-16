# Lean certificate reduction

From the project root, run `./lean/replay.ps1` in PowerShell. This rebuilds all four modules with warnings treated as errors and prints the axiom dependencies. A local minimal Windows compiler is used when present. Otherwise, install the official Lean 4.24.0 distribution separately and place its `lean` on PATH, or supply an absolute path using `-LeanExe`. Mathlib and Lake are unnecessary.

The Windows compiler used in this replay was extracted from [the official release](https://github.com/leanprover/lean4/releases/tag/v4.24.0). The verified archive `lean-4.24.0-windows.zip` has SHA-256 `c2fcf1cba1089e526e184de2a6f6763a6e15596a2991f096dfacd4a6e3ce2cdd`. The build reports commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. The local compiler directory and generated `.olean` files can be omitted when distributing sources.

A POSIX shell with Lean 4.24.0 on PATH can replay the same proofs from the project directory.

```sh
set -eu
cd lean
export LEAN_PATH="$PWD"
lean --version
for name in Reduction Sampling Hessian Cuts
do
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
done
```

The main theorem is `Tetrahedron.Table.bound_cuts`. Its precise statement and dependencies are in `Cuts.lean`. The explanatory section in `formalization.tex` distinguishes this generic proof from concrete numerical certificate checks. No certificate data or generated numerical inequalities are imported by the Lean modules.
