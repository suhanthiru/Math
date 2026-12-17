/- Elementary residual and strict-sign step for the continuous upper bound.
   Each coefficient and each monomial value is encoded by its positive
   and negative parts at common scales. The polynomial and matrix checks
   outside this file supply those data and the displayed assumptions. -/
import Init

namespace FourPointResidual
structure Term where
  a : Nat
  b : Nat
  u : Nat
  v : Nat

-- (a-b)(u-v) has positive contribution a*u + b*v.
def pos : List Term → Nat
  | [] => 0
  | t :: L => t.a * t.u + t.b * t.v + pos L

def mass : List Term → Nat
  | [] => 0
  | t :: L => t.a + t.b + mass L

theorem polynomial_bound (D : Nat) (L : List Term)
    (unit : ∀ t : Term, t ∈ L → t.u ≤ D ∧ t.v ≤ D) :
    pos L ≤ mass L * D := by
  induction L with
  | nil => simp [pos, mass]
  | cons t L ih =>
    have b := unit t (List.Mem.head L)
    have c := ih (fun s h => unit s (List.Mem.tail t h))
    simp only [pos, mass, Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ b.1)
      (Nat.mul_le_mul_left _ b.2)) c

def scale : Nat := 4 * 2 ^ 40

-- Q is the common denominator after multiplying coefficients
-- by monomial values. Strict room of 187/scale is retained.
theorem strict_sign (D Q cap reserve : Nat) (L : List Term)
    (unit : ∀ t : Term, t ∈ L → t.u ≤ D ∧ t.v ≤ D)
    (small : scale * (mass L * D) < Q)
    (budget : cap + 188 ≤ reserve) :
    scale * pos L + (cap + 187) * Q < reserve * Q := by
  have a := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left scale (polynomial_bound D L unit)) small
  calc
    scale * pos L + (cap + 187) * Q < Q + (cap + 187) * Q :=
      Nat.add_lt_add_right a _
    _ = (cap + 188) * Q := by
      rw [Nat.add_comm, ← Nat.succ_mul]
    _ ≤ reserve * Q := Nat.mul_le_mul_right _ budget

theorem three (D Q : Nat) (L : List Term)
    (unit : ∀ t : Term, t ∈ L → t.u ≤ D ∧ t.v ≤ D)
    (small : scale * (mass L * D) < Q) :
    scale * pos L + (81 + 187) * Q < (scale / (2 ^ 30)) * Q :=
  strict_sign D Q 81 (scale / (2 ^ 30)) L unit small (by decide)

theorem four (D Q : Nat) (L : List Term)
    (unit : ∀ t : Term, t ∈ L → t.u ≤ D ∧ t.v ≤ D)
    (small : scale * (mass L * D) < Q) :
    scale * pos L + (324 + 187) * Q < (scale / (2 ^ 33)) * Q :=
  strict_sign D Q 324 (scale / (2 ^ 33)) L unit small (by decide)

theorem ceiling (N K D : Nat) (lower : N * D ≤ K) (upper : K < 44 * D) :
    N ≤ 43 := by
  have h : N < 44 :=
    Nat.gt_of_not_le (fun ne => Nat.lt_irrefl K
      (Nat.lt_of_lt_of_le upper (Nat.le_trans (Nat.mul_le_mul_right D ne) lower)))
  exact Nat.le_of_lt_succ h

#print axioms polynomial_bound
#print axioms three
#print axioms four
#print axioms ceiling
end FourPointResidual
