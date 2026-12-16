import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Real scalar inequalities from the uniform fair-readout strip argument.
This file does not assume or formalize a quantum entropy inequality.
-/
namespace CQC.Strip
noncomputable section

theorem quartic_expansion (x z p u : ℝ) :
    (x+p)^2 * (z+u)^2 - x^2*z^2 - 2*x*z^2*p - 2*z*x^2*u =
    (z*p+x*u+p*u)^2 + 2*x*z*p*u := by ring

theorem two_signals (l m : ℝ) (h : l^2 + m^2 = 1) :
    2/9 ≤ (1-1/3:ℝ)^2 * (l^2 + m^2)
      + (1-1/3:ℝ)^2 / 2 * (m-l)^2 + 4/3*l*m := by
  nlinarith [sq_nonneg (l+m)]

def F (k t : ℝ) := t^2/(1-k*t^2)

theorem one_sided_mean (k d z : ℝ) (hk : 0 ≤ k)
    (hd : 0 < 1-k*d^2) (hz : 0 < 1-k*z^2) :
    (F k d - F k z)^2 ≤
      (F k d - F k z - 2*z/(1-k*z^2)^2*(d-z)) *
      (F k d + (d+z)^2) := by
  let n := z^2+2*d*z
  have hn : 0 < 1+k*n := by
    dsimp [n]
    nlinarith [mul_nonneg hk (sq_nonneg (d+z))]
  have id : (F k d - F k z - 2*z/(1-k*z^2)^2*(d-z)) *
      (F k d + (d+z)^2) - (F k d - F k z)^2 =
      (d-z)^2 * (d^2*(1+k*n) + k*n^2) / ((1-k*d^2)*(1-k*z^2)^2) := by
    unfold F
    dsimp [n]
    field_simp [hd.ne', hz.ne']
    ring_nf
    field_simp [hd.ne', hz.ne']
    ring
  apply sub_nonneg.mp
  rw [id]
  exact div_nonneg
    (mul_nonneg (sq_nonneg _) (add_nonneg
      (mul_nonneg (sq_nonneg _) hn.le) (mul_nonneg hk (sq_nonneg _))))
    (mul_nonneg hd.le (sq_nonneg _))

theorem strict_matrix (a b f g t L s : ℝ) (ha : 0 < a)
    (hg : 0 < g) (ht : 0 < t) (hL : s^2/6 ≤ L)
    (hb : b^2 ≤ a*(f+s^2/3)) :
    (b/3)^2 < a*(f/9 + 4/9*t*g + 2/9*L) := by
  nlinarith [mul_pos ha (mul_pos ht hg), mul_le_mul_of_nonneg_left hL ha.le]

theorem positive_form (a b d x y : ℝ) (ha : 0 < a)
    (hdet : b^2 < a*d) (hx : x ≠ 0) :
    0 < a*x^2 + 2*b*x*y + d*y^2 := by
  by_cases hy : y = 0
  · subst y
    simp only [mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
    exact mul_pos ha (sq_pos_of_ne_zero hx)
  · apply pos_of_mul_pos_right _ ha.le
    nlinarith [sq_nonneg (a*x+b*y), mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hy)]

theorem one_surviving_ray :
    (23/18:ℝ)*(2/3) < 1 := by norm_num

end
#print axioms quartic_expansion
#print axioms two_signals
#print axioms one_sided_mean
#print axioms strict_matrix
#print axioms positive_form
#print axioms one_surviving_ray
end CQC.Strip
