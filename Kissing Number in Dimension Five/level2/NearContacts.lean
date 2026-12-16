/- Arithmetic kernel of the shared-neighbour and profile restrictions.
   After the Euclidean projection and norm argument in the note,
   all comparisons below are integer inequalities. No Mathlib or tactics
   outside Init. No statement here verifies the SDP or geometry itself. -/
import Init
namespace NearContacts

/-- Clearing positive denominators in H(a,a) < 1669/5000 and in
    the two-root projection estimate at t=1/2, with a=999/2000. -/
theorem projection_checks :
    1001999 * 5000 < 3001999 * 1669 ∧
    501999 * 1000 < 2000000 * 251 ∧
    8 * (999 * 999) > 2000 * 2000 := by decide

/-- Given the norm implication at four common sites for any edge
    of height at most -13/64, the common count is at most three. -/
theorem at_most_three (J : Nat)
    (h : 4 ≤ J → 16 * (999 * 999) * 64 ≤ 5 * 51 * (2000 * 2000)) :
    J ≤ 3 := by
  have outer : ¬ 16 * (999 * 999) * 64 ≤ 5 * 51 * (2000 * 2000) := by decide
  cases Nat.lt_or_ge J 4 with
  | inl f => exact Nat.le_of_lt_succ f
  | inr f => exact False.elim (outer (h f))

/-- Two times the elementary cut is 2J - J(J-1). -/
theorem lens_sign (J : Nat) (h : J ≤ 3) :
    J * (J - 1) ≤ 2 * J := by
  rw [Nat.mul_comm 2]
  exact Nat.mul_le_mul_left J (Nat.pred_le_pred h)

/-- Full ordered distinct pairs of chosen objects, expanded along a list.
    This is the four-site term when the two roots are fixed. -/
def count : List Bool → Nat
  | [] => 0
  | b :: L => (if b then 1 else 0) + count L
def orderedPairs : List Bool → Nat
  | [] => 0
  | b :: L => (if b then 2 * count L else 0) + orderedPairs L

theorem count_square (L : List Bool) :
    count L * count L = count L + orderedPairs L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases x
    · simp [count, orderedPairs, ih]
    · simp only [count, orderedPairs, if_pos True.intro, Nat.mul_add, Nat.add_mul, Nat.one_mul,
        Nat.mul_one, ih, show 2 * count L = count L + count L from by rw [show 2 = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul], Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem count_cut (L : List Bool) (h : count L ≤ 3) :
    orderedPairs L ≤ 2 * count L := by
  have b := Nat.mul_le_mul_right (count L) h
  rw [count_square] at b
  rw [show 3 = 1 + 2 from rfl, Nat.add_mul, Nat.one_mul] at b
  exact Nat.le_of_add_le_add_left b

/-- The Bernstein midpoint upper estimate. -/
theorem rounded_half (a b : Nat) :
    a + b ≤ 2 * ((a+b+1) / 2) := by
  have rem := Nat.mod_lt (a+b+1) (by decide : 0 < 2)
  have e := Nat.div_add_mod (a+b+1) 2
  have k : (a+b+1)%2 ≤ 1 := Nat.le_of_lt_succ rem
  have u := Nat.add_le_add_left k (2*((a+b+1)/2))
  rw [e] at u
  exact Nat.le_of_add_le_add_right u

#print axioms projection_checks
#print axioms at_most_three
#print axioms lens_sign
#print axioms count_square
#print axioms count_cut
#print axioms rounded_half
end NearContacts
