import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebra used in the lifting proof. This includes the congruence
calculation at the global optimum and the supporting-plane remainder.
The derivatives and the entropy minimization are proved on paper. -/
namespace CQC.Swap
noncomputable section
set_option maxHeartbeats 1500000

theorem pullback_det (u v A c d q : ℝ) :
    (A-c+q*u^2)*(A-d+q*v^2)-(q*u*v)^2 =
    (A-c)*(A-d)+q*((A-d)*u^2+(A-c)*v^2) := by ring

theorem det_scaled (u v A q : ℝ) (hu : 1-u^2 ≠ 0) (hv : 1-v^2 ≠ 0) :
    let L := (1-u^2)*(1-v^2)
    let r := u^2+v^2
    let c := 1/(1-u^2)
    let d := 1/(1-v^2)
    L*((A-c)*(A-d)+q*((A-d)*u^2+(A-c)*v^2)) =
       L*A^2-(2-r)*A+1+q*(L*A*r-r+r^2-2*(u*v)^2) := by
  dsimp only
  field_simp
  ring

theorem expand_Z (t w h : ℝ) (hd : 1-t ≠ 0) (hw : 1+w ≠ 0) :
    let L := (1-t)/(1+w)^2
    let r := (t+2*w+2*w^2)/(1+w)^2
    let A := (1+w)*(1-t*h)/(1-t)
    let N := t*h*(1-h)+w*(1-t*h^2)
    L*A^2-(2-r)*A+1 = -t*N/((1+w)*(1-t)) := by
  dsimp only
  field_simp
  ring

theorem expand_B (t w h : ℝ) (hd : 1-t ≠ 0) (hw : 1+w ≠ 0) :
    let L := (1-t)/(1+w)^2
    let r := (t+2*w+2*w^2)/(1+w)^2
    let A := (1+w)*(1-t*h)/(1-t)
    let p := w/(1+w)
    L*A*r-r+r^2-2*p^2 = t*((1-h-h*w)*(t+2*w+2*w^2)+w*(1+w))/(1+w)^4 := by
  dsimp only
  field_simp
  ring

theorem tangent (t w h η : ℝ) :
    let d := 1-t
    let E := 1-t*h^2
    let N := t*h*(1-h)+w*E
    let D := (1+w)*(d-w^2)*N
    let H := d*((1-h-h*w)*(t+2*w+2*w^2)+w*(1+w))
    let a := d*(1-h)*((2-t)*h-1)
    let b := d*(3*h-1-(4-t)*h^2)+t*h*(1-h)
    let c := 1+t*h-2*h^2
    let U := 2*d+(2-t)*w
    (1+w)*(h*H-D)+η*w*U*(d-w^2)*N =
        w*((1+w)*(a+b*w+c*w^2+E*w^3)+η*U*(d-w^2)*N) := by
  dsimp only
  ring

theorem tail (t h : ℝ) (hd : 1-t ≠ 0) (ht : t ≠ 0) (hh : h ≠ 0) :
    let d := 1-t
    let j := (2-(3-t)*h)/(2*d*t*h)
    let a := d*(1-h)*((2-t)*h-1)
    let c := 1+t*h-2*h^2
    a+2*d^2*j*t*h*(1-h) = d*(1-h)^2 ∧
    c-2*d*j*t*h*(1-h) = (4*h-1)*(1-h)-d*h^2 := by
  dsimp only
  constructor <;> field_simp <;> ring

theorem tangent_remainder (u v a b x z δ p : ℝ) :
    p*(a+b-x-z) + δ/2*(u^2+v^2-x^2-z^2)
    - (p+δ*x)*(u-x) - (p+δ*z)*(v-z) =
    p*(a+b-u-v) + δ/2*((u-x)^2+(v-z)^2) := by ring

theorem swap_support (x z u v : ℝ) (hl : x+z = u+v)
    (hs : x^2+z^2 ≤ u^2+v^2) (hu : v ≤ u) :
    v ≤ x ∧ x ≤ u := by
  have hh : 0 ≤ (x-v)*(u-x) := by
    have hz : z = u+v-x := by linarith only [hl]
    rw [hz] at hs
    nlinarith only [hs]
  constructor
  · by_contra hc
    have hc' : x < v := lt_of_not_ge hc
    exact (not_lt_of_ge hh)
      (mul_neg_of_neg_of_pos (sub_neg.mpr hc') (sub_pos.mpr (lt_of_lt_of_le hc' hu)))
  · by_contra hc
    have hc' : u < x := lt_of_not_ge hc
    exact (not_lt_of_ge hh)
      (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_lt hu hc')) (sub_neg.mpr hc'))

theorem swap_mixture (x z u v : ℝ) (hl : x+z = u+v) (hu : u-v ≠ 0) :
    let p := (x-v)/(u-v)
    p*u+(1-p)*v = x ∧ p*v+(1-p)*u = z := by
  have hz : z = u+v-x := by linarith only [hl]
  dsimp only
  rw [hz]
  constructor <;> field_simp <;> ring

theorem residual (x z a b : ℝ) :
    a*x+b*z-(x^2+z^2)/4 ≤ a^2+b^2 := by
  nlinarith only [sq_nonneg (x-2*a),sq_nonneg (z-2*b)]
end
#print axioms pullback_det
#print axioms det_scaled
#print axioms expand_Z
#print axioms expand_B
#print axioms tangent
#print axioms tail
#print axioms tangent_remainder
#print axioms swap_support
#print axioms swap_mixture
#print axioms residual
end CQC.Swap
