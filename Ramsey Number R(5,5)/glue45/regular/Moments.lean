/- Lean 4.8 with only the core library. The data in a block are the
   integer column sums, weighted by the proposed proof vector. -/
namespace Moments

def total : List Int → Int
 | [] => 0
 | x :: xs => x + total xs

def square : List Int → Int
 | [] => 0
 | x :: xs => x * x + square xs

def bound (s n q : Int) := (2*q+1)*s - n*(q*(q+1))

theorem gap (x q : Int) : 0 ≤ (x-q)*(x-(q+1)) := by
  by_cases h : x ≤ q
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

theorem singleton (x q : Int) : (2*q+1)*x-q*(q+1) ≤ x*x := by
  have h := gap x q
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_comm x q] at h
  rw [Int.add_mul, Int.one_mul, Int.mul_assoc, Int.mul_add q q 1, Int.mul_one]
  omega

theorem block (xs : List Int) (q : Int) :
    bound (total xs) xs.length q ≤ square xs := by
  induction xs with
  | nil => simp [total, square, bound]
  | cons x xs ih =>
    have step := singleton x q
    unfold bound at *
    have len : (↑(xs.length.succ) : Int) = (↑xs.length)+1 := by omega
    simp only [total,square,List.length_cons,len,
      Int.mul_add (2*q+1),Int.add_mul (↑xs.length) 1,Int.one_mul]
    omega

/-- The quoted energy is the norm of the weighted columns in the three
    missing blocks. Any three integer slopes give a sound rejection test. -/
theorem cut (q₁ q₂ q₃ s₁ s₂ s₃ n₁ n₂ n₃ energy : Int)
    (neg : energy < bound s₁ n₁ q₁ + bound s₂ n₂ q₂ + bound s₃ n₃ q₃)
    (a b c : List Int)
    (ha : total a = s₁) (hb : total b = s₂) (hc : total c = s₃)
    (ra : a.length = n₁) (rb : b.length = n₂) (rc : c.length = n₃)
    (norm : energy = square a + square b + square c) : False := by
  have a₁ := block a q₁
  have a₂ := block b q₂
  have a₃ := block c q₃
  rw [ha,ra] at a₁
  rw [hb,rb] at a₂
  rw [hc,rc] at a₃
  omega

/-- The local edge bound and the exact accounting of its slack.
    The hypotheses here are the elementary double counts in the note. -/
theorem edge (d a b l : List Int) (m : Int)
    (rd : d.length = 10) (ra : a.length = 11) (rb : b.length = 11) (rl : l.length = 11)
    (sd : total d = 2*m) (sa : total a = 90-2*m) (sb : total b = 90-2*m)
    (sl : total l = 20+2*m)
    (norm : square d + square a + square b + square l = 1010-2*m) :
    15 ≤ m ∧
      (square d - (14*m-120)) + (square a - (660-22*m)) +
        (square b - (660-22*m)) + (square l - (18*m-40)) = 10*(m-15) := by
  have hd := block d 3
  have ha := block a 5
  have hb := block b 5
  have hl := block l 4
  rw [rd,sd] at hd
  rw [ra,sa] at ha
  rw [rb,sb] at hb
  rw [rl,sl] at hl
  unfold bound at *
  constructor <;> omega

#print axioms cut
#print axioms edge
end Moments
