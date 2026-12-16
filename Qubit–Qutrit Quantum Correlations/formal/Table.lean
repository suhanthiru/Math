import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Two scalar reductions in the weighted qutrit and spacing proofs.
No floating point input, interval assumptions, or native evaluation.
The endpoint matrix hypotheses in the second part are explicit.
-/

namespace CQC.Table
noncomputable section
set_option maxHeartbeats 1200000

def lam (a b : ℝ) := (a + b + Real.sqrt ((a-b)^2 + 4*a*b/3)) / 2

theorem weight_root (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a < lam a b ∧ b < lam a b ∧
    (lam a b - a) * (lam a b - b) = a*b/3 := by
  have hp : 0 < 4*a*b/3 := by positivity
  have h := Real.sq_sqrt (show 0 ≤ (a-b)^2 + 4*a*b/3 by positivity)
  have hn := Real.sqrt_nonneg ((a-b)^2 + 4*a*b/3)
  have h1 : a-b < Real.sqrt ((a-b)^2 + 4*a*b/3) := by
    by_contra! hk
    have hh := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ a-b +
      Real.sqrt ((a-b)^2 + 4*a*b/3) by linarith)
    nlinarith
  have h2 : b-a < Real.sqrt ((a-b)^2 + 4*a*b/3) := by
    by_contra! hk
    have hh := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ b-a +
      Real.sqrt ((a-b)^2 + 4*a*b/3) by linarith)
    nlinarith
  unfold lam
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-- The split Gram inequalities imply the exact weighted dual norm bound. -/
theorem weighted_dual (a b D F L M W Z : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hw : 3*W^2 ≤ 4*D*F) (hz : Z^2 ≤ L*M) :
    D + F - (L+M)/2 + W + Z ≤ lam a b * (D/a + F/b) := by
  obtain ⟨h₁,h₂,h₃⟩ := weight_root a b ha hb
  let g := (lam a b - a) / a
  let d := (lam a b - b) / b
  have hg : 0 < g := div_pos (sub_pos.mpr h₁) ha
  have hd : 0 < d := div_pos (sub_pos.mpr h₂) hb
  have hx : g*d = 1/3 := by
    dsimp only [g,d]
    rw [div_mul_div_comm, h₃]
    field_simp
  have hx' : (g*D)*(d*F) = D*F/3 := by
    calc
      _ = (g*d)*(D*F) := by ring
      _ = _ := by rw [hx]; ring
  have hs : W ≤ g*D+d*F := by
    have he : W^2 ≤ (g*D+d*F)^2 := by nlinarith [sq_nonneg (g*D-d*F)]
    have hp : 0 ≤ g*D+d*F := by positivity
    nlinarith
  have ht : Z ≤ (L+M)/2 := by nlinarith [sq_nonneg (L-M)]
  have hi : lam a b * (D/a + F/b) = D + F + g*D + d*F := by
    dsimp only [g,d]
    field_simp
    ring
  linarith

/-- The last use of Hilbert-space Cauchy-Schwarz on the measured score. -/
theorem weighted_primal (m k n w : ℝ) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hw : 0 ≤ w) (hc : m^2 ≤ k*n) (hn : n ≤ w*m) : m ≤ w*k := by
  rcases hm.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hw hk
  · exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hn hk]) h

def loss (u v w t : ℝ) := u*(1+t)^2 + v*(1-t)^2 + 4*w

/-- The two extreme score gaps imply the entire interval comparison. -/
theorem spacing_range (p q : ℝ) (h : 0 < p+q)
    (hp : 7*q ≤ 10*p) (hq : 7*p ≤ 10*q) :
    -(3/17 : ℝ) ≤ (p-q)/(p+q) ∧ (p-q)/(p+q) ≤ 3/17 := by
  exact ⟨(le_div_iff₀ h).mpr (by linarith), (div_le_iff₀ h).mpr (by linarith)⟩

/-- The test function consists of the two scaled skew terms and an arbitrary
affine term. Eliminate the interpolation parameter without division. -/
theorem interpolate (u v w t A B : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hl : -(3/17 : ℝ) ≤ t) (hr : t ≤ 3/17)
    (h₁ : 0 ≤ A - B*(3/17) + (560/867)*loss u v w (-(3/17)))
    (h₂ : 0 ≤ A + B*(3/17) + (560/867)*loss u v w (3/17)) :
    0 ≤ A + B*t + (2/3)*loss u v w t := by
  have hi :
      A + B*t + (2/3)*loss u v w t =
      ((3-17*t)/6)*(A - B*(3/17) + (560/867)*loss u v w (-(3/17))) +
      ((3+17*t)/6)*(A + B*(3/17) + (560/867)*loss u v w (3/17)) +
      (2/3)*(u*(t+9/289)^2 + v*(t-9/289)^2 + (36/289)*w) := by
    unfold loss
    ring
  rw [hi]
  have h₃ : 0 ≤ (3-17*t)/6 := by linarith
  have h₄ : 0 ≤ (3+17*t)/6 := by linarith
  exact add_nonneg (add_nonneg (mul_nonneg h₃ h₁) (mul_nonneg h₄ h₂)) (by positivity)

/-- Algebra after the constrained dual comparison on the two measured scores. -/
theorem spacing_conclude (g L e H m a b : ℝ)
    (hg : L+e ≤ 2*g)
    (hl : H-b ≤ L)
    (he : -(43/200)*a ≤ e)
    (hm : m ≤ (43/200)*a+b)
    (hd : 2*((43/200)*a+b)-m ≤ H) : 0 ≤ g := by
  linarith

#print axioms weight_root
#print axioms weighted_dual
#print axioms weighted_primal
#print axioms spacing_range
#print axioms interpolate
#print axioms spacing_conclude

end
end CQC.Table
