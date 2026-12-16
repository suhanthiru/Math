/- Standalone Lean 4 with the core library.
   Soundness of combining the weighted parity inequalities of the crossing
   matrix. All coefficients, including the norm bound, are assumed to have
   been scaled by a common positive denominator. -/
namespace Prices
variable {V W : Type}
def tot (s : List V) (f : V → Int) : Int :=
  match s with
  | [] => 0
  | x :: xs => f x + tot xs f

theorem mono (s : List V) (f g : V → Int) (h : ∀ x, f x ≤ g x) :
    tot s f ≤ tot s g := by
  induction s with
  | nil => exact Int.le_refl _
  | cons i s ih => simp only [tot]; have := h i; omega

theorem plus (s : List V) (f g : V → Int) :
    tot s (fun x => f x + g x) = tot s f + tot s g := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [tot, ih]; omega

theorem scale (s : List V) (c : Int) (f : V → Int) :
    tot s (fun x => c * f x) = c * tot s f := by
  induction s with
  | nil => simp [tot]
  | cons x xs ih => simp only [tot, ih, Int.mul_add]

def score (x : Int) := if x = 1 then (5:Int) else if x = -1 then (-6:Int) else 0

theorem individual (x z R : Int) (h : x = -1 ∨ x = 0 ∨ x = 1) :
  z*x + R*score x ≤ max 0 (max (z+5*R) (-z-6*R)) := by
  rcases h with h|h|h
  · rw [h]
    simp [score, Int.mul_neg, Int.mul_comm R]
    omega
  · rw [h]
    simp [score]
    omega
  · rw [h]
    simp [score, Int.mul_comm R]
    omega

/-- The input norm is the nonnegative integer linear combination of
    parity-corrected squared norms. Its coordinates are C, z, y.
    Use R > 0 and nonnegative excess on all internal pairs. -/
theorem price (u : List V) (p : List W)
    (C R T O F : Int) (z x : V → Int) (y E : W → Int)
    (signs : ∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1)
    (mass : tot p E = F)
    (same_opposite : tot u (fun i => score (x i)) = 5*T-6*O)
    (pos : 0 < R) (nonneg : ∀ i, 0 ≤ E i)
    (cap : ∀ i, y i ≤ R)
    (norm : 0 ≤ C + tot u (fun i => z i * x i) + tot p (fun i => y i * E i))
    (bound : C + tot u (fun i => max 0 (max (z i + 5*R) (-z i - 6*R))) < 20*R) :
    5*(T-O)-19 ≤ F+O := by
  have lin := mono u _ _ (fun i => individual (x i) (z i) R (signs i))
  rw [plus, scale, same_opposite] at lin
  have pair := mono p _ _ (fun i => Int.mul_le_mul_of_nonneg_right (cap i) (nonneg i))
  rw [scale, mass] at pair
  by_cases h : 5*T-6*O < F+20
  · omega
  · have fail := Int.mul_le_mul_of_nonneg_left (show F+20 ≤ 5*T-6*O by omega) (Int.le_of_lt pos)
    rw [Int.mul_add, Int.mul_comm R 20] at fail
    omega

/-- In particular the norm lower bound per odd coordinate is one. -/
theorem parity (s : List V) (v : V → Int) (p : Int)
    (same : ∀ i, v i % 2 = p) :
    (s.length:Int)*p ≤ tot s (fun i => v i * v i) := by
  induction s with
  | nil => simp [tot]
  | cons i s ih =>
    have m := same i
    have l : p ≤ v i * v i := by
      by_cases h : v i = 0
      · rw [h,Int.mul_zero]
        omega
      · by_cases k : 0 ≤ v i
        · have a := Int.mul_le_mul_of_nonneg_right (show 1 ≤ v i by omega) k
          rw [Int.one_mul] at a
          omega
        · have a := Int.mul_le_mul_of_nonneg_right (show 1 ≤ -v i by omega) (show 0 ≤ -v i by omega)
          rw [Int.one_mul,Int.neg_mul_neg] at a
          omega
    have step : (↑s.length.succ : Int) = ↑s.length + 1 := by omega
    simp only [List.length_cons,step,Int.add_mul,Int.one_mul,tot]
    omega
#print axioms price
#print axioms parity
end Prices
