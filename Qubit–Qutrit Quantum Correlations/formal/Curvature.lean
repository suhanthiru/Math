import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Real-variable bounds used in the qubit--qutrit CQC argument.
The theorem scalar_log_bounds includes the comparison with the logarithm.
-/
namespace CQC

private theorem sq_non (x : ℝ) : 0 ≤ x^2 := by positivity

noncomputable section

def P₁ (s : ℝ) : ℝ :=
  5/3 - 5*s + 67/35*s^2 + 661/315*s^3 + 145/77*s^4

def P₂ (s : ℝ) : ℝ :=
  2/3 - 8/5*s + 44/105*s^2 + 32/63*s^3 + 36/77*s^4

def P₃ (s : ℝ) : ℝ :=
  1/30 - 7/60*s + 3/35*s^2 + 5/63*s^3

theorem tangent_cert (s u A B C D E : ℝ)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hc : 0 < C) (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : (B+3*D*u^2+4*E*u^3)^2 < 4*C*(A-2*D*u^3-3*E*u^4)) :
    0 < A + B*s + C*s^2 + D*s^3 + E*s^4 := by
  have h₃ : 0 ≤ D*(s-u)^2*(s+2*u) := by positivity
  have h₄ : 0 ≤ E*(s-u)^2*(s^2+2*s*u+3*u^2) := by positivity
  have hq : 0 < 4*C*(A-2*D*u^3-3*E*u^4+(B+3*D*u^2+4*E*u^3)*s+C*s^2) := by
    linarith only [h, sq_non (2*C*s+(B+3*D*u^2+4*E*u^3))]
  have hq' := pos_of_mul_pos_right hq (by positivity)
  linarith only [hq', h₃, h₄]

theorem P₁_pos {s : ℝ} (hs : 0 ≤ s) : 0 < P₁ s := by
  have h := tangent_cert s (8/15) (5/3) (-5) (67/35) (661/315) (145/77)
    hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold P₁
  linarith only [h]

theorem P₂_pos {s : ℝ} (hs : 0 ≤ s) : 0 < P₂ s := by
  have h := tangent_cert s (3/5) (2/3) (-8/5) (44/105) (32/63) (36/77)
    hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold P₂
  linarith only [h]

theorem P₃_pos {s : ℝ} (hs : 0 ≤ s) : 0 < P₃ s := by
  have h := tangent_cert s (1/2) (1/30) (-7/60) (3/35) (5/63) 0
    hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold P₃
  linarith only [h]

/-- Once the three polynomial lower bounds are supplied, all three scalar
bounds follow. T is the function in the paper evaluated at s. -/
theorem scalar_bounds {s T : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : 1 < T)
    (h₁ : s * P₁ s ≤ (5+36*s-18*s^2)*T-(5+36*s))
    (h₂ : s * P₂ s ≤ (2+9*s-5*s^2)*T-(2+9*s))
    (h₃ : s * P₃ s ≤ (2-s)*(T+11/60*s)-2) :
    let δ := (1-1/T)/s
    s * (1/δ-2) < 5/18 ∧ 2*s/(2-s)*(1/δ-2) < 2/5 ∧
    2/(2-s)-T < 11/60*s := by
  have ha := lt_of_lt_of_le (mul_pos hs (P₁_pos hs.le)) h₁
  have hb := lt_of_lt_of_le (mul_pos hs (P₂_pos hs.le)) h₂
  have hc := lt_of_lt_of_le (mul_pos hs (P₃_pos hs.le)) h₃
  have t : 0 < T := by linarith
  have a : 0 < T-1 := by linarith
  have b : 0 < 2-s := by linarith
  have e : 1 / ((1-1/T)/s) = (T*s)/(T-1) := by
    rw [show 1-1/T = (T-1)/T by field_simp]
    field_simp
  dsimp only
  rw [e]
  refine ⟨?_,?_,?_⟩
  · field_simp
    linarith only [ha]
  · field_simp
    linarith only [hb]
  · field_simp
    linarith only [hc]

theorem det_sufficient {δ x z a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (1-2*δ)*x*z ≤ δ*(a*z+b*x)) :
    (1-δ)^2*x*z ≤ (δ*x+a)*(δ*z+b) := by
  linarith only [h, mul_nonneg ha hb]

/-- Finite algebra for the inverse diagonal curvature majorant. -/
theorem tangential_identity (x y z a b c : ℝ) :
    let s := x^2+y^2+z^2
    0 ≤ s*(a^2+b^2+c^2) + (x*a+y*b+z*c)^2
         - 2*(x^2*a^2+y^2*b^2+z^2*c^2) := by
  dsimp only
  linarith only [sq_non (x*b+y*a), sq_non (x*c+z*a), sq_non (y*c+z*b)]

theorem two_ray_close {B A L : ℝ} (hB : B ≤ 21/25)
    (hA : A ≤ 1) (hlog : L ≥ 13/12 + 1 - 3*A) :
    11/30*(1-A) ≤ 2*(1-B)/15*(5+6*L+A/2) := by
  have h : 35/2*(1-A) ≤ 5+6*L+A/2 := by linarith
  have h' : 0 ≤ 5+6*L+A/2 := by linarith
  linarith [mul_nonneg (sub_nonneg.mpr hB) h']

theorem split_constant : (200:ℝ)/63 < (1+18/23)^2 := by norm_num

/-! A self-contained comparison with a rational function.
Only the elementary log bounds are needed from SpecialFunctions. -/
open Filter Set
open scoped Topology

private theorem log_slope_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hn : y ≠ x) :
    min (1/y) (1/x) ≤ slope Real.log x y ∧ slope Real.log x y ≤ max (1/y) (1/x) := by
  have hu : Real.log y - Real.log x ≤ (y-x)/x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    rwa [sub_div, div_self hx.ne']
  have hl : (y-x)/y ≤ Real.log y - Real.log x := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne', inv_div] at h
    rwa [sub_div, div_self hy.ne']
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hn with h | h
  · constructor
    · apply le_trans (min_le_right _ _)
      rw [le_div_iff_of_neg (sub_neg.mpr h)]
      convert hu using 1
      ring
    · apply le_trans _ (le_max_left _ _)
      rw [div_le_iff_of_neg (sub_neg.mpr h)]
      convert hl using 1
      ring
  · constructor
    · apply le_trans (min_le_left _ _)
      rw [le_div_iff₀ (sub_pos.mpr h)]
      convert hl using 1
      ring
    · apply le_trans _ (le_max_right _ _)
      rw [div_le_iff₀ (sub_pos.mpr h)]
      convert hu using 1
      ring

private theorem dlog {x : ℝ} (hx : 0 < x) : HasDerivAt Real.log (1/x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hi : Tendsto (fun y : ℝ => 1/y) (𝓝[≠] x) (𝓝 (1/x)) :=
    tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) hx.ne'
  have hc : Tendsto (fun _ : ℝ => 1/x) (𝓝[≠] x) (𝓝 (1/x)) := tendsto_const_nhds
  have hmin := hi.min hc
  have hmax := hi.max hc
  rw [min_self] at hmin
  rw [max_self] at hmax
  have hb : ∀ᶠ y in 𝓝[≠] x,
      min (1/y) (1/x) ≤ slope Real.log x y ∧ slope Real.log x y ≤ max (1/y) (1/x) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)]
      with y hne hy
    exact log_slope_bounds hx hy hne
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

private theorem dinv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => 1/u) (-1/(x*x)) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hi : Tendsto (fun y : ℝ => -1/(y*x)) (𝓝[≠] x) (𝓝 (-1/(x*x))) :=
    tendsto_const_nhds.div
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds) (mul_pos hx hx).ne'
  apply hi.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx)]
    with y hne hy
  have h : y-x ≠ 0 := sub_ne_zero.mpr hne
  have h' : 0 < y := hy
  rw [slope_def_field]
  field_simp
  ring

def A (u : ℝ) := (Real.log (1+u) - Real.log (1-u))/2

def N (s : ℝ) := 11 - 16/3*s - 4/5*s^2 - 8/35*s^3 - 4/63*s^4

def R (s : ℝ) := N s / (11-9*s)

private theorem dA {x : ℝ} (h : 0 ≤ x) (h' : x < 1) :
    HasDerivAt A (1/(1-x^2)) x := by
  have hp : 0 < 1+x := by linarith
  have hm : 0 < 1-x := by linarith
  have h₂ : 0 < 1-x^2 := by nlinarith
  have d := hasDerivAt_id' x
  have da := (dlog hp).comp (h:=fun y : ℝ => 1+y) x (d.const_add 1)
  have db := (dlog hm).comp (h:=fun y : ℝ => 1-y) x (d.const_sub 1)
  convert (da.sub db).div_const 2 using 1
  field_simp
  ring

private def dN (s : ℝ) := -16/3 - 8/5*s - 24/35*s^2 - 16/63*s^3

private theorem derivN (s : ℝ) : HasDerivAt N (dN s) s := by
  have d := hasDerivAt_id' s
  have d₁ := (d.const_mul (16/3)).const_sub 11
  have d₂ := d₁.sub ((d.fun_pow 2).const_mul (4/5))
  have d₃ := d₂.sub ((d.fun_pow 3).const_mul (8/35))
  convert d₃.sub ((d.fun_pow 4).const_mul (4/63)) using 1
  unfold dN
  ring

private theorem derivR {s : ℝ} (hs : s < 1) :
    HasDerivAt R ((dN s*(11-9*s)+9*N s)/(11-9*s)^2) s := by
  have h : 0 < 11-9*s := by linarith
  have di := (dinv h).comp s (((hasDerivAt_id' s).const_mul 9).const_sub 11)
  convert (derivN s).mul di using 1
  · ext y
    change N y/(11-9*y) = N y*(1/(11-9*y))
    ring
  · simp only [Function.comp_apply]
    field_simp

private def Δ (x : ℝ) := A x - x * R (x^2)

set_option maxHeartbeats 1000000 in
theorem deriv_delta {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt Δ (4*x^12/((1-x^2)*(11-9*x^2)^2)) x := by
  have h : x^2 < 1 := by nlinarith
  have h₁ : 0 < 1-x^2 := by linarith
  have h₂ : 0 < 11-9*x^2 := by linarith
  have dr := (derivR h).comp (h:=fun y : ℝ => y^2) x (hasDerivAt_pow 2 x)
  convert (dA hx hx').sub ((hasDerivAt_id' x).mul dr) using 1
  simp only [Function.comp_apply, R]
  generalize he : 11-9*x^2 = d
  have hd : 0 < d := he ▸ h₂
  field_simp
  rw [← he]
  unfold dN N
  ring

theorem rational_lower {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    R s ≤ A (Real.sqrt s) / Real.sqrt s := by
  have hx := Real.sqrt_pos_of_pos hs
  have hx' : Real.sqrt s < 1 := (Real.sqrt_lt hs.le (by norm_num)).2 (by simpa using hs')
  have hh : ∀ x ∈ Icc 0 (Real.sqrt s),
      HasDerivAt Δ (4*x^12/((1-x^2)*(11-9*x^2)^2)) x :=
    fun _ h => deriv_delta h.1 (h.2.trans_lt hx')
  have hm : MonotoneOn Δ (Icc 0 (Real.sqrt s)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x h => (hh x h).continuousAt.continuousWithinAt
    · exact fun x h => (hh x (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro x h
      have hw := interior_subset h
      rw [(hh x hw).deriv]
      have h₀ := hw.1
      have h₁ := hw.2.trans_lt hx'
      have h₂ : 0 < 1-x^2 := by nlinarith
      positivity
  have z := hm (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx.le
  have hz : Δ 0 = 0 := by simp [Δ,A]
  rw [hz, Δ, Real.sq_sqrt hs.le] at z
  exact (le_div_iff₀ hx).mpr (by linarith)

set_option maxHeartbeats 1000000 in
theorem scalar_log_bounds {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let T := (Real.log (1+Real.sqrt s)-Real.log (1-Real.sqrt s))/(2*Real.sqrt s)
    let δ := (1-1/T)/s
    s * (1/δ-2) < 5/18 ∧ 2*s/(2-s)*(1/δ-2) < 2/5 ∧
    2/(2-s)-T < 11/60*s := by
  let T := (Real.log (1+Real.sqrt s)-Real.log (1-Real.sqrt s))/(2*Real.sqrt s)
  have h : R s ≤ T := by
    unfold T
    convert rational_lower hs hs' using 1
    unfold A
    ring
  have hp : 0 < 11-9*s := by linarith
  have h₁ : 5+36*s-18*s^2 > 0 := by nlinarith
  have h₂ : 2+9*s-5*s^2 > 0 := by nlinarith
  have h₃ : 2-s > 0 := by linarith
  have p : 1 < R s := by
    unfold R N
    rw [lt_div_iff₀ hp]
    have h4 : s^4 ≤ s^3 := by nlinarith [mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr hs'.le)]
    have h3 : s^3 ≤ s^2 := by nlinarith [mul_nonneg (pow_nonneg hs.le 2) (sub_nonneg.mpr hs'.le)]
    nlinarith
  apply scalar_bounds hs hs' (p.trans_le h)
  · have e : (5+36*s-18*s^2)*R s-(5+36*s) =
        s*P₁ s + (199/11)*s^6/(11-9*s) := by
      unfold R
      generalize he : 11-9*s = d
      have hd : 0 < d := he ▸ hp
      field_simp
      rw [← he]
      unfold N P₁
      ring
    have c : 0 ≤ (199/11)*s^6/(11-9*s) := by positivity
    linarith only [e,c,mul_le_mul_of_nonneg_left h h₁.le]
  · have e : (2+9*s-5*s^2)*R s-(2+9*s) =
        s*P₂ s + (448/99)*s^6/(11-9*s) := by
      unfold R
      generalize he : 11-9*s = d
      have hd : 0 < d := he ▸ hp
      field_simp
      rw [← he]
      unfold N P₂
      ring
    have c : 0 ≤ (448/99)*s^6/(11-9*s) := by positivity
    linarith only [e,c,mul_le_mul_of_nonneg_left h h₂.le]
  · have e : (2-s)*(R s+11/60*s)-2 =
        s*P₃ s + (7/9)*s^5/(11-9*s) := by
      unfold R
      generalize he : 11-9*s = d
      have hd : 0 < d := he ▸ hp
      field_simp
      rw [← he]
      unfold N P₃
      ring
    have c : 0 ≤ (7/9)*s^5/(11-9*s) := by positivity
    linarith only [e,c,mul_le_mul_of_nonneg_left h h₃.le]

/-- Strict numerical margin in the collinear conditional-bias criterion. -/
theorem collinear_constant : (0:ℝ) < 2 * Real.sqrt (3/8) - 28/23 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3/8 by norm_num), Real.sqrt_nonneg (3/8)]

/-- The pointwise integrand comparison. Here p,q are the two measured
hinge functions, k their common upper bound, and u,v,f the three
curvatures. This is a real inequality, prior to integration. -/
theorem collinear_margin {p q k u v f : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp' : p ≤ k) (hq' : q ≤ k) (hk : Real.sqrt (3/8) * (p+q) ≤ k)
    (h₁ : u + 18/23*v ≤ f) (h₂ : 18/23*u + v ≤ f) :
    (2 * Real.sqrt (3/8) - 28/23) * (p+q) * min u v ≤
    (p+q)*(f-u-v) + (k-p)*u + (k-q)*v := by
  have h : -(5/23) * min u v ≤ f-u-v := by
    rcases le_total u v with h|h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  linarith only [mul_le_mul_of_nonneg_left h (add_nonneg hp hq),
    mul_le_mul_of_nonneg_left (min_le_left u v) (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left (min_le_right u v) (sub_nonneg.mpr hq'),
    mul_le_mul_of_nonneg_right hk (le_min hu hv)]

end
end CQC
#print axioms CQC.scalar_log_bounds
#print axioms CQC.scalar_bounds
#print axioms CQC.tangential_identity
#print axioms CQC.two_ray_close
#print axioms CQC.collinear_constant
#print axioms CQC.collinear_margin
