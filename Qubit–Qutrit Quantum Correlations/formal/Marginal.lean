import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The choice of orientation in the qutrit marginal test. We assume
the determinant comparison P + Q ≥ 1 and explicitly state all
other scalar hypotheses. No evaluation of a finite grid.
-/
namespace CQC.Marginal
noncomputable section
set_option maxHeartbeats 2000000

/-- From the centered squared norm, bound the product of three
probabilities using the discriminant of the trace-zero cubic. -/
theorem prod_lower (x y z v : ℝ) (hs : x+y+z=0) (hv : 0 ≤ v)
    (h : x^2+y^2+z^2 = 6*v^2) :
    (1-2*v)*(1+v)^2 ≤ (1+x)*(1+y)*(1+z) := by
  have hz : z = -x-y := by linarith
  subst z
  have hq : x^2+x*y+y^2 = 3*v^2 := by nlinarith
  have hf : (2*v+x)*(x-v)^2 = 2*v^3+x*y*(-x-y) := by
    have he := congrArg (fun t : ℝ => x*t) hq
    dsimp only at he
    linarith
  have hx : 0 ≤ 2*v+x := by nlinarith [sq_nonneg (x+2*y)]
  have h₁ := mul_nonneg hx (sq_nonneg (x-v))
  linarith

/-- If both oriented ratios are too large, total purity must be small. -/
theorem small_sum (a b P Q c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 1 ≤ P+Q)
    (hp : P*(b+c*a) < b*(1-3*a/2))
    (hq : Q*(a+c*b) < a*(1-3*b/2)) :
    3*(a+b)/2 < 1-c := by
  have h₁ := mul_lt_mul_of_pos_right hp (show 0 < a+c*b by positivity)
  have h₂ := mul_lt_mul_of_pos_right hq (show 0 < b+c*a by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hd (show 0 ≤ (b+c*a)*(a+c*b) by positivity)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ a*b*(1+c) by positivity)
  linarith

/-- The endpoint comparison when b is the smaller squared norm. -/
theorem small_impossible (a b Q v c : ℝ) (hc : 0 < c)
    (he : c^2 = 2*(1-c)) (hb : 0 < b)
    (hab : b ≤ a) (hv : 0 ≤ v) (hv2 : v^2=3*b/2)
    (hl : (1-2*v)*(1+v)^2 ≤ Q)
    (hq : Q*(a+c*b) < a*(1-3*b/2))
    (hs : 3*(a+b)/2 < 1-c) : False := by
  have ha : 0 < a := lt_of_lt_of_le hb hab
  have hv3 : 2*v < c := by nlinarith
  have hc1 : 1/2 < c := by nlinarith
  have hc2 : c < 1 := by nlinarith
  have hc3 : 0 ≤ c - 2*(1-c)*(v+c/2) := by
    have hh := mul_le_mul_of_nonneg_left
       (show v+c/2 ≤ c by linarith) (show 0 ≤ 2*(1-c) by linarith)
    nlinarith
  have hh := mul_nonneg (show 0 ≤ c/2-v by linarith) hc3
  have h₁ : c^2-2*v^2 ≤ c*(1-v-2*v^2) := by
    have h₂ := congrArg (fun t : ℝ => c*t) he
    dsimp only at h₂
    linarith
  have h₂ : 3*a < c*(1-v-2*v^2) := by linarith
  have hr := mul_lt_mul_of_pos_right h₂ (show 0 < b*(1+v) by positivity)
  have ht := mul_le_mul_of_nonneg_right hl (show 0 ≤ a+c*b by positivity)
  have hw : a*(1-3*b/2) - a*(1-2*v)*(1+v)^2 = 3*a*b*(1+v) := by
    have hm := congrArg (fun t : ℝ => a*(3+2*v)*t) hv2
    dsimp only at hm
    linarith
  linarith

/-- Given both three-point product bounds, one orientation works. -/
theorem choose (a b P Q u v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : 1 ≤ P+Q)
    (hu : 0 ≤ u) (hu2 : u^2 = 3*a/2) (hp : (1-2*u)*(1+u)^2 ≤ P)
    (hv : 0 ≤ v) (hv2 : v^2 = 3*b/2) (hq : (1-2*v)*(1+v)^2 ≤ Q) :
    b*(1-3*a/2) ≤ P*(b+(Real.sqrt 3-1)*a) ∨
    a*(1-3*b/2) ≤ Q*(a+(Real.sqrt 3-1)*b) := by
  let c := Real.sqrt 3-1
  have h₀ := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
  have h₁ := Real.sqrt_nonneg 3
  have hc : 0 < c := by dsimp [c]; nlinarith
  have he : c^2 = 2*(1-c) := by dsimp [c]; nlinarith
  by_contra! h
  have hs := small_sum a b P Q c ha hb hc hd h.1 h.2
  rcases le_total a b with hab | hab
  · exact small_impossible b a P u c hc he ha hab hu hu2 hp h.1 (by linarith)
  · exact small_impossible a b Q v c hc he hb hab hv hv2 hq h.2 hs

#print axioms prod_lower
#print axioms small_sum
#print axioms small_impossible
#print axioms choose
end
end CQC.Marginal
