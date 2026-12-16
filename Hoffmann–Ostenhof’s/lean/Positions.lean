import ShortCycles
import PositionsTable
/- Position 0 is the origin of the chosen cyclic indexing.
   d = 0 denotes the exceptional set [0,1,2], d > 0 the pair [0,d]. -/
namespace Removable
namespace Positions

def exceptions (d : Nat) : List Nat := if d = 0 then [0,1,2] else [0,d]

def allowed (n d : Nat) : Prop :=
  (5 ≤ n ∧ n ≤ 12 ∧ d = 0) ∨
  (4 ≤ n ∧ n ≤ 12 ∧ n%2 = 0 ∧ 1 ≤ d ∧ 2*d < n)
instance (n d : Nat) : Decidable (allowed n d) := by unfold allowed; infer_instance

def cache : Array (Array (Array Int)) :=
  ((List.range 13).map fun n => (positionsText.getD n #[]).map (Data.decode n)).toArray

def weights (n d : Nat) : Weight :=
  let row := (cache.getD n #[]).getD d #[]
  fun i m => if i ∈ exceptions d then 0 else row.getD (i*2^n+m) 0

theorem skips (n d : Nat) : ∀ i ∈ exceptions d, ∀ m, weights n d i m = 0 :=
  fun i h m => by simp [weights,h]

theorem table_checked :
    (List.range 13).all (fun n => (List.range 6).all (fun d =>
      !decide (allowed n d) || certificate n (weights n d))) = true := by
  native_decide

theorem checked {n d : Nat} (h : allowed n d) : certificate n (weights n d) = true := by
  have bounds : n < 13 ∧ d < 6 := by unfold allowed at h; omega
  have hn := List.all_eq_true.mp table_checked n (List.mem_range.mpr bounds.1)
  have hd := List.all_eq_true.mp hn d (List.mem_range.mpr bounds.2)
  simpa [h] using hd

end Positions

namespace Cubic
variable {V E : Type} (G : Cubic V E)

theorem position_hit {n d : Nat} (h : Positions.allowed n d)
    {e : Nat → E} (r : G.Ring n e) (finite : ∃ l : List E, ∀ x, x ∈ l)
    (P : (E → Hue) → Prop) (good : ∀ f, P f → G.Tait f) (ne : ∃ f, P f)
    (cl : ∀ j f, P f → P (G.swap j f)) :
    ∃ i < n, i ∉ Positions.exceptions d ∧ ∃ f, P f ∧
      G.Access f (f (e i)) (G.l (e i)) (G.r (e i)) :=
  G.hit (by unfold Positions.allowed at h; omega) r finite P good ne cl
    _ _ (Positions.skips n d) (Positions.checked h)

theorem beyond_pair {n d : Nat} (lo : 4 ≤ n) (hi : n ≤ 12) (ev : n%2 = 0)
    (hd : 1 ≤ d) (hd' : 2*d < n)
    {e : Nat → E} (r : G.Ring n e) (finite : ∃ l : List E, ∀ x, x ∈ l)
    (ne : ∃ f, G.Tait f) :
    ∃ i < n, i ≠ 0 ∧ i ≠ d ∧ G.White (e i) := by
  have ok : Positions.allowed n d := .inr ⟨lo,hi,ev,hd,hd'⟩
  obtain ⟨i,hi,h,w⟩ := G.removable (by omega) r finite ne _ _
    (Positions.skips n d) (Positions.checked ok)
  simp [Positions.exceptions,show d ≠ 0 by omega] at h
  exact ⟨i,hi,h.1,h.2,w⟩

theorem beyond_three {n : Nat} (lo : 5 ≤ n) (hi : n ≤ 12)
    {e : Nat → E} (r : G.Ring n e) (finite : ∃ l : List E, ∀ x, x ∈ l)
    (ne : ∃ f, G.Tait f) :
    ∃ i < n, 3 ≤ i ∧ G.White (e i) := by
  have ok : Positions.allowed n 0 := .inl ⟨lo,hi,rfl⟩
  obtain ⟨i,hi,h,w⟩ := G.removable (by omega) r finite ne _ _
    (Positions.skips n 0) (Positions.checked ok)
  simp [Positions.exceptions] at h
  exact ⟨i,hi,by omega,w⟩

#print axioms beyond_pair
#print axioms beyond_three

end Cubic
end Removable
