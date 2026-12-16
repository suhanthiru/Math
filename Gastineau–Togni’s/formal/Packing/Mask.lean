import Packing.Sequence

/-! The bits used by the search have the expected edge-index meanings. -/
namespace Packing.Dense
variable {a b c d t m j : Nat}

theorem inc_bit (m k j : Nat) :
    (incident m (k+1)).testBit j = true ↔ k = j ∨ (k+m-1)%m = j := by
  have h : k+1+m-2 = k+m-1 := by omega
  simp [incident,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,h]

theorem near_bit (m k j : Nat) : (nearby m (k+1)).testBit j = true ↔
    (k = j ∨ (k+m-1)%m = j) ∨ (k+1)%m = j ∨ (k+m-2)%m = j := by
  have h : k+1+m-3 = k+m-2 := by omega
  simp [nearby,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,h,inc_bit,or_assoc]

theorem inc_bounded (hm : 0 < m) (h : t ≤ m) (b : (incident m t).testBit j = true) : j < m := by
  cases t with
  | zero => simp [incident] at b
  | succ k =>
    rcases (inc_bit _ _ _).mp b with rfl|rfl
    · omega
    · exact Nat.mod_lt _ hm

theorem near_bounded (hm : 0 < m) (h : t ≤ m) (b : (nearby m t).testBit j = true) : j < m := by
  cases t with
  | zero => simp [nearby] at b
  | succ k =>
    rcases (near_bit _ _ _).mp b with l|rfl|rfl
    · exact inc_bounded hm h ((inc_bit _ _ _).mpr l)
    · exact Nat.mod_lt _ hm
    · exact Nat.mod_lt _ hm

theorem hit_bit (hm : 5 ≤ m) (hj : j < m) (h : t = j ∨ t = (j+1)%m) :
    (incident m (t+1)).testBit j = true := by
  apply (inc_bit _ _ _).mpr
  rcases h with rfl|rfl
  · exact .inl rfl
  right
  rw [show (j+1)%m + m - 1 = (j+1)%m + (m-1) by omega,Nat.mod_add_mod,
    show j+1+(m-1)=j+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]

theorem neighborhood_bit (hm : 5 ≤ m) (hj : j < m)
    (h : (t = j ∨ t = (j+1)%m) ∨ t = (j+m-1)%m ∨ t = (j+2)%m) :
    (nearby m (t+1)).testBit j = true := by
  apply (near_bit _ _ _).mpr
  rcases h with l|rfl|rfl
  · exact .inl ((inc_bit _ _ _).mp (hit_bit hm hj l))
  · right; left
    rw [Nat.mod_add_mod,show j+m-1+1=j+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  · right; right
    rw [show (j+2)%m + m - 2 = (j+2)%m + (m-2) by omega,Nat.mod_add_mod,
      show j+2+(m-2)=j+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]

theorem full_window (hm : 5 ≤ m) (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (cover : ∀ j, j < m →
      (incident m a).testBit j = true ∨ (nearby m b).testBit j = true ∨
      (nearby m c).testBit j = true ∨ (incident m d).testBit j = true) :
    blocked m a b c d = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro j
  have pos : 0 < m := by omega
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  by_cases hj : j < m
  · simp only [decide_eq_true hj,Bool.or_eq_true,or_assoc]
    exact cover j hj
  rw [decide_eq_false hj]
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [Bool.or_eq_true,or_assoc] at bad
  rcases bad with i|i|i|i
  · exact hj (inc_bounded pos ha i)
  · exact hj (near_bounded pos hb i)
  · exact hj (near_bounded pos hc i)
  · exact hj (inc_bounded pos hd i)

end Packing.Dense
