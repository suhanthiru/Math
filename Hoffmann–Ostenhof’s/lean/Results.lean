import Splice
import ShortCycles

namespace Removable.Cubic

variable {V E : Type} (G : Cubic V E)

theorem short_cycle_flow {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 13)
    {e : Nat → E} (r : G.Ring n e)
    (inj : ∀ i < n, ∀ j < n, e i = e j → i = j)
    (finite : ∃ l : List E, ∀ x, x ∈ l)
    (ne : ∃ f, G.Flow f ∧ ∀ i, f i ≠ kz) :
    ∃ i < n, ∃ j < n, e i ≠ e j ∧ G.White (e i) ∧ G.White (e j) ∧
      (n%2 ≠ 0 → ∃ k < n, e k ≠ e i ∧ e k ≠ e j ∧ G.White (e k)) :=
  G.short_cycle lo hi r inj finite (G.klein_iff_tait.mp ne)

theorem short_cycle_coloring {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 13)
    {e : Nat → E} (r : G.Ring n e)
    (inj : ∀ i < n, ∀ j < n, e i = e j → i = j)
    (finite : ∃ l : List E, ∀ x, x ∈ l)
    (ne : ∃ f, G.Tait f) :
    ∃ i < n, ∃ j < n, e i ≠ e j ∧ G.Suppressed (e i) ∧ G.Suppressed (e j) ∧
      (n%2 ≠ 0 → ∃ k < n, e k ≠ e i ∧ e k ≠ e j ∧ G.Suppressed (e k)) := by
  simpa only [G.white_iff_suppressed] using G.short_cycle lo hi r inj finite ne

#print axioms short_cycle_flow
#print axioms short_cycle_coloring
end Removable.Cubic
