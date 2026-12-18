import Lake
open Lake DSL

package removable where
  precompileModules := true

@[default_target]
lean_lib ShortCycles where
  roots := #[`Network, `Totals, `Balance, `Table, `Weights, `ShortCycles,
    `PositionsTable, `Positions, `Arithmetic, `Exchange, `EdgeExample, `Splice, `Results, `Five,
    `PathTable, `PathCount, `Six, `Matching, `CutBalance, `Cut, `ReflectionTable, `Reflection]

