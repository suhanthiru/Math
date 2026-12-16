import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Algebra in the proof for a single commuting conditional observable.
The analytic and interval bounds for the signed qubit chord are separate.
-/
namespace CQC.Score
noncomputable section
set_option maxHeartbeats 1400000

theorem oddPair (x y a b : ℝ) :
    ((a+b+(x*a-y*b))/2)^2+((a+b-(x*a-y*b))/2)^2 =
      ((a+b)^2+(x*a-y*b)^2)/2 := by ring

theorem correction (d b n p m : ℝ)
    (hs : n^2*b^2=2*m^2)
    (ht : b+p=1) :
    d+b/2-m^2 = d + p*b*n^2/2 + b*(1-n^2)/2 := by
  have h : (b+p-1)*b*n^2=0 := by rw [sub_eq_zero.mpr ht]; ring
  nlinarith only [h,hs]

theorem completion (c v a t : ℝ) (ht : 0 < t) (hv : t < v) :
    1-c^2/(v-t) ≤ 1+a^2/t-(-c+a)^2/v := by
  have h : (1+a^2/t-(-c+a)^2/v) - (1-c^2/(v-t))
           = (a*(v-t)+c*t)^2/((v-t)*v*t) := by
    have hv' : 0 < v := lt_trans ht hv
    have hd : 0 < v-t := sub_pos.mpr hv
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h]
  have hv' : 0 < v := lt_trans ht hv
  have hd : 0 < v-t := sub_pos.mpr hv
  positivity

theorem basic (j m T : ℝ) (hj : -1 < j) (hj' : j < 1)
    (hm : 0 < m) (hm' : m ≤ 1/3) (hT : j^2/3 ≤ T-1) :
    m/(1+m/2) < 4/(1+j)*(1-1/(T+m/4)) := by
  have h1 : 0 < 1+j := by linarith
  have ht : 0 < T := by nlinarith [sq_nonneg j]
  have base : 0 < 4*(T-1) - j*m + (1-j)*m^2/4 := by
    by_cases hj0 : j < 1/4
    · have hh : 0 < (1/4-j)*m^2 := by
        exact mul_pos (by linarith) (by positivity)
      nlinarith only [hT, hh, sq_nonneg (8*j-3*m)]
    · have hj1 : 0 < j := by linarith
      have ha : 0 ≤ j*(4*j/3-m) :=
        mul_nonneg hj1.le (by linarith)
      have hb : 0 < (1-j)*m^2 := mul_pos (by linarith) (by positivity)
      nlinarith only [hT,ha,hb]
  have hpos : 0 ≤ (1-j)*(T-1)*m :=
    mul_nonneg (mul_nonneg (by linarith) (by nlinarith [sq_nonneg j])) hm.le
  have haux : 0 < 1+m/2 := by positivity
  have haux' : 0 < T+m/4 := by positivity
  field_simp
  nlinarith only [base,hpos]

-- The chord of the perspective expression at t=0 and t=1.
theorem perspective (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t)
    (ht' : t ≤ 1) :
    r*(1-2*t)^2/(r+t) ≤ (1-t)+t*r/(r+1) := by
  have d : (1-t)+t*r/(r+1)-r*(1-2*t)^2/(r+t) =
        t*(1-t)*(2*r+1)^2/((r+t)*(r+1)) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [d]
  have z : 0 ≤ 1-t := by linarith
  positivity

theorem vertexM (j : ℝ) :
    4*(43/544 + (1-43/544)*(j^2/3)) >
       (43/157)*(1+43/544)*(1+j) := by
  nlinarith only [sq_nonneg (j-1/8),sq_nonneg (j+1/8)]

theorem vertexW (j : ℝ) (hj : -(2/5) ≤ j) :
    (4/3)*j^2*(1+j) + (172/2401)*(1-j)*(4+10*j) >
        (43/157)*(1+j)^2 := by
  by_cases hs : j < 0
  · have hh : 0 ≤ j^2*(j+2/5) := mul_nonneg (sq_nonneg j) (by linarith)
    have ht : 0 ≤ (-j)*(j+2/5) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hh,ht,hs,sq_nonneg j]
  · have hz : 0 ≤ j := le_of_not_gt hs
    have hc : 0 ≤ j^3 := by positivity
    nlinarith only [hc,sq_nonneg (j-1/5),sq_nonneg j]

theorem far (j : ℝ) (hj : j ≤ -(2/5)) :
    4*j^2/3 > (43/157)*(1+j) := by
  nlinarith [sq_nonneg (j+2/5)]

theorem otherVertex (r m T : ℝ) (hr : 0 < r)
    (hm : 0 ≤ m) (hT : 1 ≤ T) :
    (r/(1+r))*(2*m/(1+m/4)) ≤ 2*(1+r)*(1-1/(T+m/4)) := by
  have ht : 0 < T := by linarith
  have H : 0 ≤ (r-1)^2*m := mul_nonneg (sq_nonneg _) hm
  have HH : 2*m/(1+m/4)*r/(1+r) ≤ 2*(1+r)*(1-1/(1+m/4)) := by
    field_simp
    nlinarith only [H]
  rw [show r/(1+r)*(2*m/(1+m/4)) = 2*m/(1+m/4)*r/(1+r) by ring]
  apply le_trans HH
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

end
end CQC.Score

#print axioms CQC.Score.basic
#print axioms CQC.Score.completion
#print axioms CQC.Score.perspective
#print axioms CQC.Score.vertexM
#print axioms CQC.Score.vertexW
#print axioms CQC.Score.otherVertex
