/- Weighted weak duality for the cut-augmented four-point problem.
   Use nonnegative integers for both signs after clearing denominators.
   The matrix trace inequality and localizer signs are explicit hypotheses.
   This file does not certify the archived input matrices. -/
import Init

namespace FourPoint
variable {A : Type}

/-- Sum over a finite atom list, counting repetitions. -/
def sumW (w f : A → Nat) : List A → Nat
  | [] => 0
  | a :: L => w a * f a + sumW w f L

theorem linear (L : List A) (w f g : A → Nat) :
    sumW w (fun a => f a + g a) L = sumW w f L + sumW w g L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [sumW, ih, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem mono (L : List A) (w f g : A → Nat) (h : ∀ a, f a ≤ g a) :
    sumW w f L ≤ sumW w g L := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih => exact Nat.add_le_add (Nat.mul_le_mul_left _ (h a)) ih

/-- z marks the singleton objective. p - q is the kernel row,
    u - v is the sum of the weighted additional cuts. -/
theorem weak_duality (L : List A) (w z p q u v : A → Nat) (K : Nat)
    (rows : ∀ a, z a + (p a + u a) ≤ q a + v a)
    (traceBound : sumW w q L ≤ K + sumW w p L)
    (cutSign : sumW w v L ≤ sumW w u L) :
    sumW w z L ≤ K := by
  have h := mono L w (fun a => z a + (p a + u a)) (fun a => q a + v a) rows
  rw [linear, linear, linear] at h
  have h' := Nat.le_trans h (Nat.add_le_add traceBound cutSign)
  rw [Nat.add_assoc K] at h'
  exact Nat.le_of_add_le_add_right h'

/-- A rational objective represented in common units cannot fall below
    43 once the exact (14,22) witness hypotheses have been checked. -/
theorem floor1422 (L : List A) (w z p q u v : A → Nat) (K unit : Nat)
    (unitPos : 0 < unit)
    (mass : 140737488355328 * sumW w z L = 6060968400220743 * unit)
    (rows : ∀ a, z a + (p a + u a) ≤ q a + v a)
    (traceBound : sumW w q L ≤ K + sumW w p L)
    (cutSign : sumW w v L ≤ sumW w u L) :
    43 * unit < K := by
  have m := weak_duality L w z p q u v K rows traceBound cutSign
  have cmp : 140737488355328 * 43 < 6060968400220743 := by decide
  have scaled := Nat.mul_lt_mul_of_pos_right cmp unitPos
  rw [Nat.mul_assoc, ← mass] at scaled
  have low : 43 * unit < sumW w z L :=
    Nat.gt_of_not_le (fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le scaled
      (Nat.mul_le_mul_left 140737488355328 e)))
  exact Nat.lt_of_lt_of_le low m

#print axioms weak_duality
#print axioms floor1422

/-- The corresponding (14,24) witness and the degree-twelve mixture pass the
    same comparison.  Both mass equalities are discharged externally. -/
theorem floor_of_data (L : List A) (w z p q u v : A → Nat) (K unit num den : Nat)
    (unitPos : 0 < unit)
    (mass : den * sumW w z L = num * unit)
    (cmp : den * 43 < num)
    (rows : ∀ a, z a + (p a + u a) ≤ q a + v a)
    (traceBound : sumW w q L ≤ K + sumW w p L)
    (cutSign : sumW w v L ≤ sumW w u L) :
    43 * unit < K := by
  have m := weak_duality L w z p q u v K rows traceBound cutSign
  have scaled := Nat.mul_lt_mul_of_pos_right cmp unitPos
  rw [Nat.mul_assoc, ← mass] at scaled
  have low : 43 * unit < sumW w z L :=
    Nat.gt_of_not_le (fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le scaled
      (Nat.mul_le_mul_left den e)))
  exact Nat.lt_of_lt_of_le low m

theorem floor1424 (L : List A) (w z p q u v : A → Nat) (K unit : Nat)
    (unitPos : 0 < unit)
    (mass : 70368744177664 * sumW w z L = 3032661614609607 * unit)
    (rows : ∀ a, z a + (p a + u a) ≤ q a + v a)
    (traceBound : sumW w q L ≤ K + sumW w p L)
    (cutSign : sumW w v L ≤ sumW w u L) :
    43 * unit < K :=
  floor_of_data L w z p q u v K unit 3032661614609607 70368744177664
    unitPos mass (by decide) rows traceBound cutSign

theorem floor1424deg12 (L : List A) (w z p q u v : A → Nat) (K unit : Nat)
    (unitPos : 0 < unit)
    (mass : 7036874417766400000000 * sumW w z L = 302699466448410775115041 * unit)
    (rows : ∀ a, z a + (p a + u a) ≤ q a + v a)
    (traceBound : sumW w q L ≤ K + sumW w p L)
    (cutSign : sumW w v L ≤ sumW w u L) :
    43 * unit < K :=
  floor_of_data L w z p q u v K unit 302699466448410775115041 7036874417766400000000
    unitPos mass (by decide) rows traceBound cutSign

theorem floor1426 (L : List A) (w z p q u v : A → Nat) (K unit : Nat)
    (unitPos : 0 < unit)
    (mass : 140737488355328 * sumW w z L = 6060323882994575 * unit)
    (rows : ∀ a, z a + (p a + u a) ≤ q a + v a)
    (traceBound : sumW w q L ≤ K + sumW w p L)
    (cutSign : sumW w v L ≤ sumW w u L) :
    43 * unit < K :=
  floor_of_data L w z p q u v K unit 6060323882994575 140737488355328
    unitPos mass (by decide) rows traceBound cutSign

theorem floor1822 (L : List A) (w z p q u v : A → Nat) (K unit : Nat)
    (unitPos : 0 < unit)
    (mass : 17592186044416 * sumW w z L = 760520942251021 * unit)
    (rows : ∀ a, z a + (p a + u a) ≤ q a + v a)
    (traceBound : sumW w q L ≤ K + sumW w p L)
    (cutSign : sumW w v L ≤ sumW w u L) :
    43 * unit < K :=
  floor_of_data L w z p q u v K unit 760520942251021 17592186044416
    unitPos mass (by decide) rows traceBound cutSign

theorem floor2222 (L : List A) (w z p q u v : A → Nat) (K unit : Nat)
    (unitPos : 0 < unit)
    (mass : 17592186044416 * sumW w z L = 759702711325515 * unit)
    (rows : ∀ a, z a + (p a + u a) ≤ q a + v a)
    (traceBound : sumW w q L ≤ K + sumW w p L)
    (cutSign : sumW w v L ≤ sumW w u L) :
    43 * unit < K :=
  floor_of_data L w z p q u v K unit 759702711325515 17592186044416
    unitPos mass (by decide) rows traceBound cutSign

theorem floor2222deg12 (L : List A) (w z p q u v : A → Nat) (K unit : Nat)
    (unitPos : 0 < unit)
    (mass : 17179869184000000000 * sumW w z L = 741723917459224067817 * unit)
    (rows : ∀ a, z a + (p a + u a) ≤ q a + v a)
    (traceBound : sumW w q L ≤ K + sumW w p L)
    (cutSign : sumW w v L ≤ sumW w u L) :
    43 * unit < K :=
  floor_of_data L w z p q u v K unit 741723917459224067817 17179869184000000000
    unitPos mass (by decide) rows traceBound cutSign

#print axioms floor2222deg12
#print axioms floor2222
#print axioms floor1822
#print axioms floor1426
#print axioms floor1424
#print axioms floor1424deg12

end FourPoint
