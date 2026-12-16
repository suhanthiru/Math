import Packing.Sequence

/-! Finite search for the one forbidden position. The second polygon
has length five. Start the first at the restricted position, placing
the link of position two at position zero on the second polygon. -/
namespace Packing.Gaps
open Dense

def finish : Word → Bool
  | a :: b :: c :: l => a == 0 && 2 ≤ l.length && l.length % 2 == 0 && blocked 5 0 a b c
  | _ => false

/-- An exhausted search budget rejects every prefix. Acceptance proves
the cutoff sufficient even without a separate bound on the length. -/
def test (accept : Word → Bool) : Nat → Word → Bool
  | 0, _ => false
  | k+1, r => (!finish r || accept r.reverse) &&
    (List.range 6).all fun x => !step 5 r x || test accept k (x :: r)

structure Pattern (n : Nat) (p : Nat → Nat) : Prop where
  size : 5 ≤ n
  odd : n % 2 = 1
  start : p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 1
  final : p (n-1) = 0
  period : p n = p 0
  bound : ∀ i, p i ≤ 5
  unique : ∀ i j, i < n → j < n → p i ≠ 0 → p i = p j → i = j
  joins : ∀ i, 2 ≤ i → i+1 < n → allowed 5 (p (i+1)) (p i) = true
  window : ∀ i, i+3 ≤ n → blocked 5 (p (i+3)) (p (i+2)) (p (i+1)) (p i) = true

namespace Pattern
variable {n i : Nat} {p : Nat → Nat} (P : Pattern n p)
include P

theorem next (hi : 3 ≤ i) (hi' : i < n) : step 5 (back p i) (p i) = true := by
  have fresh : (p i == 0 || !(back p i).contains (p i)) = true := by
    by_cases z : p i = 0
    · simp [z]
    have no : p i ∉ back p i := by
      rw [mem_back]
      rintro ⟨j,hj,eq⟩
      exact (Nat.ne_of_gt hj) (P.unique i j hi' (by omega) z eq.symm)
    simp [no]
  -- A definitional equality on a known prefix avoids regenerating
  -- the private splitters for Dense.step from Packing.Sequence.
  have step_cons (a b c x : Nat) (r : Word) : step 5 (a :: b :: c :: r) x =
      ((x == 0 || !(a :: b :: c :: r).contains x) && allowed 5 x a &&
        blocked 5 x a b c) := rfl
  obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3,by omega⟩
  rw [back_succ,back_succ,back_succ] at fresh ⊢
  rw [step_cons,fresh,Bool.true_and,Bool.and_eq_true]
  exact ⟨P.joins (k+2) (by omega) hi',P.window k (by omega)⟩

theorem last : finish (back p n) = true := by
  have hn := P.size
  have odd := P.odd
  have h := P.window (n-3) (by omega)
  rw [show n-3+3 = n by omega,P.period,P.start.1,show n-3+2 = n-1 by omega,
    show n-3+1 = n-2 by omega] at h
  rw [back_three _ _ (by omega)]
  rw [P.final] at h
  simp [finish,back,h,P.final]
  omega

theorem valid {accept : Word → Bool} {k : Nat} (hi : 3 ≤ i) (le : i ≤ n)
    (ok : test accept k (back p i) = true) : accept (back p n).reverse = true := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    rw [test,Bool.and_eq_true] at ok
    by_cases eq : i = n
    · simpa [eq,P.last] using ok.1
    apply ih (i := i+1) (by omega) (by omega)
    have v := List.all_eq_true.mp ok.2 (p i) (List.mem_range.mpr (by have := P.bound i; omega))
    simpa [back_succ,P.next hi (by omega : i < n)] using v

end Pattern

def words : List Word :=
  [[0,0,1,3,0],
   [0,0,1,3,0,4,2,5,0],
   [0,0,1,3,0,5,2,4,0],
   [0,0,1,3,5,0,2,4,0],
   [0,0,1,3,5,0,4,2,0],
   [0,0,1,3,5,2,0],
   [0,0,1,4,0],
   [0,0,1,4,0,2,5,3,0],
   [0,0,1,4,0,3,5,2,0],
   [0,0,1,4,2,0,3,5,0],
   [0,0,1,4,2,0,5,3,0],
   [0,0,1,4,2,5,0]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem checked : test words.contains 10 [1,0,0] = true := by
  decide +kernel

theorem Pattern.words_mem {n : Nat} {p : Nat → Nat} (P : Pattern n p) :
    (List.range n).map p ∈ words := by
  have t : back p 3 = [1,0,0] := by
    rw [show back p 3 = [p 2,p 1,p 0] by rfl,P.start.1,P.start.2.1,P.start.2.2]
  have h := P.valid (accept := words.contains) (k := 10) (i := 3) (by decide)
    (by have := P.size; omega) (t.symm ▸ checked)
  simpa [back] using h

#print axioms Pattern.words_mem
end Packing.Gaps
