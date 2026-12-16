import Lean.Replay

/-!
Optional second pass over the compiled declarations. This file is a standalone
utility, outside the imports of the theorems. Run after a clean build with

    lake env lean --run Replay.lean

Start from Init and Std and send the safe, total declarations back to the Lean
kernel, including all certificate calculations. Refuse added axioms. As in
Lean.Environment.replay, compiler-generated unsafe and partial auxiliaries
are omitted. Check that the public results appear in the new environment.
-/
open Lean

def isProof : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}, {module := `Std}] {}
  let trial := args == ["--selection"]
  if !trial && !args.isEmpty then
    throw <| IO.userError "expected no arguments, or --selection for a shorter test"
  let mods : Array Import := if trial then #[{module := `Selection}]
    else #[{module := `Network}, {module := `Packing}, {module := `Selection}]
  let src ← importModules mods {}
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut skipped := 0
  for mod in src.header.moduleNames, data in src.header.moduleData do
    unless [`Network, `Packing, `Selection].any (·.isPrefixOf mod) do continue
    for ci in data.constants do
      let n := ci.name
      if fresh.contains n || (base.constants.find? n).isSome then continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Unexpected axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
      else
        fresh := fresh.insert n ci
        if isProof ci then proofs := proofs + 1
  -- The standard replay kernel environment puts the modules in a
  -- single namespace. Catch a collision of private auxiliary names
  -- here, before starting the expensive replay.
  let mut keys : Std.HashMap Name Name := {}
  for (n, ci) in fresh do
    let key := privateToUserName n
    if let some prev := keys[key]? then
      throw <| IO.userError s!"Private name collision between {prev} and {n}"
    keys := keys.insert key n
    for dep in ci.getUsedConstantsAsSet do
      unless fresh.contains dep || (base.constants.find? dep).isSome do
        throw <| IO.userError s!"Uncovered dependency {dep} in {n}"
  IO.println s!"Replaying {fresh.size} declarations including {proofs} theorems over Init and Std."
  IO.println s!"Omitted unsafe or partial auxiliaries: {skipped}. Added axioms: 0."
  (← IO.getStdout).flush
  let replayed ← base.replay fresh
  for (n, _) in fresh do
    unless (replayed.constants.find? n).isSome do
      throw <| IO.userError s!"Missing declaration {n}"
  let targets := if trial then [`Selection.Board.select] else
    [`Network.Subcubic.prescribed_packing, `Network.Subcubic.fixed_edges,
      `Network.Subcubic.bridge_packing, `Network.Subcubic.minimum_packing,
      `Network.Subcubic.root_packing, `Network.Subcubic.assigned_packing,
      `Network.Subcubic.root_with_colors, `Network.Subcubic.fixed_with_roots,
      `Network.Subcubic.specified_with_colors,
      `Network.Subcubic.specified_bridge, `Network.Subcubic.characterization,
      `Network.Subcubic.gastineau_togni]
  for n in targets do
    unless (fresh[n]?.map isProof).getD false do
      throw <| IO.userError s!"Missing target theorem {n}"
    IO.println s!"Replayed {n}"
  IO.println "Kernel replay completed."
