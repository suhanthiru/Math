/- Exact tie-breaking for the rational allocator. After denominator clearing
   each coefficient is integral. A lower binary digit block distinguishes
   all 1024 subsets without reversing any original strict comparison. -/
import Interpretation
open Ten Ten.Semantics
namespace Ten.Perturb

def binary (g : Nat) : Int := Int.ofNat (2^(g%10))
def lift (w : Weights) (g : Nat) : Int := 1024 * w g + binary g

theorem dot_split (p w : Weights) (xs : List Nat) :
    dot p (lift w) xs = 1024 * dot p w xs + dot p binary xs := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    simp only [dot, ih, lift, Int.mul_add, ← Int.mul_assoc]
    rw [Int.mul_comm (p x) 1024]
    omega

def digit (a k : Nat) : Int :=
  if a.testBit k then Int.ofNat (2^k) else 0

theorem digit_eq (a k : Nat) :
    digit a k = Int.ofNat (a / (2^k) % 2) * Int.ofNat (2^k) := by
  unfold digit
  rw [Nat.testBit_to_div_mod]
  rcases Nat.mod_two_eq_zero_or_one (a/(2^k)) with h|h <;> simp [h]

def packed (a : Nat) :=
  digit a 0 + (digit a 1 + (digit a 2 + (digit a 3 + (digit a 4 + (digit a 5 + (digit a 6 + (digit a 7 + (digit a 8 + (digit a 9)))))))))

theorem packed_eq (a : Nat) (ha : a < 1024) : packed a = (a:Int) := by
  simp [packed, digit_eq]
  omega

theorem bit_mul (p : Prop) [Decidable p] (x : Int) :
    (if p then (1:Int) else 0)*x = (if p then x else 0) := by
  by_cases h : p <;> simp [h]

set_option maxHeartbeats 1200000 in
theorem bin_eq (i a : Nat) (hi : i ∈ N) (ha : a < 1024) :
    scores binary i a = (a:Int) := by
  rw [← packed_eq a ha]
  have enumerated : List.range 40 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39] := by rfl
  simp only [N,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl <;>
    simp [scores,enumerated,dot,present,binary,packed,digit,bit_mul]

theorem lifted_eq (w : Weights) (i a : Nat) (hi : i ∈ N) (ha : a < 1024) :
    scores (lift w) i a = 1024 * scores w i a + (a:Int) := by
  unfold scores
  rw [dot_split]
  exact congrArg (fun z => 1024 * scores w i a + z) (bin_eq i a hi ha)

theorem generic (w : Weights) : distinct (scores (lift w)) := by
  intro i hi a b ha hb dif
  rw [lifted_eq w i a hi ha,lifted_eq w i b hi hb]
  intro eq
  by_cases h : scores w i a < scores w i b
  · omega
  by_cases h' : scores w i b < scores w i a
  · omega
  omega

theorem preserve (w : Weights) (i a b : Nat) (hi : i ∈ N)
    (ha : a < 1024) (hb : b < 1024) (h : scores w i a < scores w i b) :
    scores (lift w) i a < scores (lift w) i b := by
  rw [lifted_eq w i a hi ha,lifted_eq w i b hi hb]
  omega

theorem recover (w : Weights) {x : Allocation} (hx : legal x = true)
    (ef : EFX (scores (lift w)) x) : EFX (scores w) x := by
  intro i hi j hj ne g hg
  have ha := bounded hx i hi
  have hb := bounded hx j hj
  have ho := ef i hi j hj ne g hg
  rw [lifted_eq w i _ hi (by omega),lifted_eq w i _ hi ha] at ho
  omega

theorem nonnegative (w : Weights) (hw : ∀ j, 0 ≤ w j) (g : Nat) :
    0 ≤ lift w g := by
  have h : 0 ≤ binary g := Int.ofNat_zero_le _
  have hw' := hw g
  unfold lift
  omega

/-- Integer inputs, conditional only on existence on the generic subclass.
    The returned allocation is physically unchanged. -/
theorem generic_suffices
    (solve : ∀ w : Weights, (∀ j, 0 ≤ w j) → distinct (scores w) →
      ∃ x, legal x = true ∧ filled x = true ∧ EFX (scores w) x)
    (w : Weights) (hw : ∀ j, 0 ≤ w j) :
    ∃ x, legal x = true ∧ filled x = true ∧ EFX (scores w) x := by
  obtain ⟨x,hx,hfull,he⟩ := solve (lift w) (nonnegative w hw) (generic w)
  exact ⟨x,hx,hfull,recover w hx he⟩

#print axioms generic_suffices
#print axioms generic
#print axioms recover
end Ten.Perturb
