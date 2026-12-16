import Std

/-! Integer certificates used in the directed obstruction.
If u = 3(p-k) and v = 3p-k, the j-th summand below is v times
the linear interpolation of 2^z at z = j u / v. -/
namespace Removable.Interval

def scaled (p k : Nat) : Nat :=
  let u := 3 * (p-k)
  let v := 3*p-k
  ((List.range 7).map (fun j => 2^((j*u)/v) * (v + (j*u)%v))).sum

def bound (p k num den : Nat) : Prop :=
  den * (p * (3*p-k)) + num * (3*p-k) ≤ den * scaled p k

instance (p k num den : Nat) : Decidable (bound p k num den) := by
  unfold bound
  infer_instance

set_option maxRecDepth 4000
set_option maxHeartbeats 900000

theorem first (p : Nat) (lo : 39 ≤ p) (hi : p ≤ 65) :
    bound p 18 2 11 := by
  have h : ∀ i : Fin 27, bound (39+i.val) 18 2 11 := by decide +kernel
  have hi' := h ⟨p-39, by omega⟩
  change bound (39+(p-39)) 18 2 11 at hi'
  rw [show 39+(p-39)=p by omega] at hi'
  exact hi'

theorem second (p : Nat) (lo : 26 ≤ p) (hi : p ≤ 32) :
    bound p 12 145 11 := by
  have h : ∀ i : Fin 7, bound (26+i.val) 12 145 11 := by decide +kernel
  have hi' := h ⟨p-26, by omega⟩
  change bound (26+(p-26)) 12 145 11 at hi'
  rw [show 26+(p-26)=p by omega] at hi'
  exact hi'

#print axioms first
#print axioms second

/-- Lower bound on the cleared numerator of the Moore estimate on
a shore of order s with boundary at most D. -/
def gap (s D minimum : Nat) : Prop :=
  s * (3*s-D) + minimum ≤ 2 * scaled s D

instance (s D minimum : Nat) : Decidable (gap s D minimum) := by
  unfold gap
  infer_instance

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem shores :
    (∀ i : Fin 234, gap (14+i.val) 4 23) ∧
    (∀ i : Fin 8, gap (8+i.val) 8 96) ∧
    (∀ i : Fin 7, gap (15+i.val) 14 95) ∧
    (∀ i : Fin 31, gap (19+i.val) 17 52) ∧
    (∀ i : Fin 167, gap (34+i.val) 24 252) ∧
    (∀ i : Fin 150, gap (41+i.val) 27 84) := by
  decide +kernel

#print axioms shores
end Removable.Interval
