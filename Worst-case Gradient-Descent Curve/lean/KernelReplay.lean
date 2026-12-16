import Lean.Replay
import Lean.Util.CollectAxioms

/-!
A second pass through Lean's own kernel after a Lake build.
Run with **lake env lean --run KernelReplay.lean** (from lean/).
We read the project's .olean data without importing their declarations into
the starting environment, then replay the dependency closure of the results.
The base is the external library environment. This is not a different kernel.
-/
open Lean

def claims : Array Name := #[
  `THG.gradient_upper, `THG.gradient_attained, `THG.sharp_line, `THG.optimum,
  `THG.gradient_rigidity,
  `THG.gradient_attained_space, `THG.orthogonal_example, `THG.terminal_region, `THG.realize_region,
  `THG.sharp_space, `THG.balanced_example, `THG.prox_upper, `THG.prox_attained,
  `THG.prox_region, `THG.prox_realize_region, `THG.Region.gap, `THG.Region.gap_possible,
  `THG.prox_gap_bound, `THG.prox_gap_attained,
  `THG.conjecture_three, `THG.sharp_all_steps, `THG.best_step, `THG.best_equal_curvature,
  `THG.near_modes, `THG.textbook]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo : List Name := [`THG]
  let mut done : NameSet := {}
  let mut libs : Array Import := #[]
  let mut objects : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if done.contains name then continue
    done := done.insert name
    let (data, _) ← readModuleData (← findOLean name)
    for entry in data.constants do
      objects := objects.insert entry.name entry
    for imp in data.imports do
      if (`THG).isPrefixOf imp.module then
        todo := imp.module :: todo
      else if !libs.any (fun x => x.module == imp.module) then
        libs := libs.push imp
  let base ← importModules libs {} (trustLevel := 0)
  let mut needed : Std.HashMap Name ConstantInfo := {}
  let mut stack := claims.toList
  while !stack.isEmpty do
    let name := stack.head!
    stack := stack.tail!
    if needed.contains name then continue
    if let some info := objects[name]? then
      if info.isUnsafe || info.isPartial then
        throw <| IO.userError s!"Unsupported declaration {name}"
      if let .axiomInfo _ := info then
        throw <| IO.userError s!"Project axiom {name}"
      needed := needed.insert name info
      for dep in info.getUsedConstantsAsSet do
        if objects.contains dep then stack := dep :: stack
      if let .inductInfo ind := info then
        stack := ind.ctors ++ stack
    else
      throw <| IO.userError s!"Missing project constant {name}"
  for name in claims do
    if base.contains name then throw <| IO.userError s!"Already imported {name}"
  IO.println s!"Replaying {needed.size} declarations on top of external libraries"
  let env ← Environment.replay needed base
  let allow : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in claims do
    let some (.thmInfo _) := env.find? name | throw <| IO.userError s!"Missing theorem {name}"
    let (_, s) := ((CollectAxioms.collect name).run env).run {}
    for ax in s.axioms do
      unless allow.contains ax do
        throw <| IO.userError s!"Unexpected axiom {ax} for {name}"
    IO.println s!"{name} passed {s.axioms}"
  IO.println "Kernel replay complete."
