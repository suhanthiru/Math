/- Validity of the primitive T8 inequality on every finite nonnegative
   integer-capacity graph, with no hypothesis left on the doubled table.
   The table is the stored map `T8V.F`. Its edge tests and the completeness
   of the stored inputs are kernel evaluations in Table/U*.lean, assembled
   in Table/Top.lean. The pins are checked here. -/
import Table.Top

namespace T8V
open Interval CutModel

set_option maxRecDepth 100000

theorem pins_ok : ∀ t : Fin 9, ∀ i : Fin 100,
    fmap F (T8.terminal t) i = T8.doubledPin t i := by
  decide +kernel

/-- The stored map satisfies every obligation of `DoubledTable`. -/
theorem table : T8.DoubledTable (fmap F) :=
  doubled idOf F all_leaves (fun t => funext (pins_ok t))

end T8V

namespace T8
open Interval CutModel

/-- **Validity of T8.** For every finite graph with nonnegative integer
    capacities and every placement of the nine terminals, the min-cut
    entropies satisfy the primitive eight-party inequality. -/
theorem valid {V : Type} (vs : List V) (all : ∀ v, v ∈ vs)
    (g : Graph V) (τ : Terminal → V) (S : Shore Terminal → Nat)
    (hc : Entropy g τ S) : rhs S ≤ lhs S :=
  graph_validity vs all g τ S hc (T8V.fmap T8V.F) T8V.table

#print axioms valid
end T8
