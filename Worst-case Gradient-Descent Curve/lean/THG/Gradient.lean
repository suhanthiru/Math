import THG.Examples
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The first-order quadratic model and the usual gradient definition. -/
noncomputable section
set_option maxHeartbeats 2400000
open scoped RealInnerProductSpace Topology
open Filter Asymptotics InnerProductSpace
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def SmoothSC (μ L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  (∀ x, HasGradientAt f (g x) x) ∧
  (∀ x y, ‖g x-g y‖ ≤ L*‖x-y‖) ∧
  (∀ x y, μ*‖x-y‖^2 ≤ 2*(f x - f y - ⟪g y,x-y⟫))

theorem Curv.smooth {μ L : ℝ} {f : E → ℝ} {g : E → E} (hf : Curv μ L f g)
    (hμ : 0 ≤ μ) (hL : 0 < L) : SmoothSC μ L f g := by
  refine ⟨?_,?_,fun x y => (hf x y).1⟩
  · intro x
    rw [hasGradientAt_iff_isLittleO, isLittleO_iff]
    intro ε he
    filter_upwards [Metric.ball_mem_nhds x (div_pos he hL)] with y hy
    rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀ hL] at hy
    obtain ⟨hl,hu⟩ := hf y x
    have hr : 0 ≤ f y-f x-⟪g x,y-x⟫ := by
      linarith only [hl,mul_nonneg hμ (sq_nonneg ‖y-x‖)]
    rw [Real.norm_eq_abs,abs_of_nonneg hr]
    linarith only [hr,hu,mul_le_mul_of_nonneg_right hy.le (norm_nonneg (y-x))]
  · intro x y
    have qi := interp (hf.relaxed hμ le_rfl) (by linarith)
    have co := add_nonneg (qi x y) (qi y x)
    rw [pair_I] at co
    have hc : ‖g x-g y‖^2 ≤ L*⟪g x-g y,x-y⟫ := by
      unfold V U at co
      rw [sub_zero,sub_self,zero_smul,sub_zero,show 1+(L-1)=L by ring,
        inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm] at co
      linarith
    have v := hc.trans (mul_le_mul_of_nonneg_left
      (real_inner_le_norm (g x-g y) (x-y)) hL.le)
    by_contra! hn
    have pos : 0 < ‖g x-g y‖ := (mul_nonneg hL.le (norm_nonneg _)).trans_lt hn
    linarith only [v,mul_lt_mul_of_pos_left hn pos]

/-- Descent lemma from the gradient Lipschitz inequality, by a scalar mean value theorem. -/
theorem SmoothSC.curv {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : SmoothSC μ L f g) : Curv μ L f g := by
  intro x y
  refine ⟨hf.2.2 x y,?_⟩
  let d := x-y
  let z := fun t : ℝ => y+t • d
  let b := (L/2)*‖d‖^2
  let φ := fun t : ℝ => f (z t) - (t*t)*b
  let ψ := fun t : ℝ => ⟪g (z t),d⟫ - (t+t)*b
  have diff : ∀ t, HasDerivAt φ (ψ t) t := by
    intro t
    have dz : HasDerivAt z d t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const d).const_add y)
    have df : HasDerivAt (fun s => f (z s)) ⟪g (z t),d⟫ t := by
      simpa only [toDual_apply,Function.comp_def] using
        (hf.1 (z t)).hasFDerivAt.comp_hasDerivAt t dz
    have sq : HasDerivAt (fun s => (s*s)*b) ((t+t)*b) t := by
      simpa only [one_mul,mul_one] using
        (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const b)
    exact df.sub sq
  have cont : Continuous φ := continuous_iff_continuousAt.mpr fun t => (diff t).continuousAt
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope φ ψ (show (0:ℝ) < 1 by norm_num)
    cont.continuousOn (fun s _ => diff s)
  have bound := (real_inner_le_norm (g (z c)-g y) d).trans
    (mul_le_mul_of_nonneg_right (hf.2.1 (z c) y) (norm_nonneg d))
  have normc : ‖z c-y‖ = c*‖d‖ := by
    rw [show z c-y = c • d by unfold z; module, norm_smul, Real.norm_eq_abs, abs_of_pos hc.1]
  rw [inner_sub_left,normc] at bound
  have e1 : z 1 = x := by unfold z d; module
  have e0 : z 0 = y := by simp [z]
  simp only [φ,ψ,e1,e0,zero_mul,one_mul,sub_zero,div_one,b] at eq
  change 2*(f x-f y-⟪g y,d⟫) ≤ L*‖d‖^2
  linarith only [bound,eq]

/-- The dimension-free upper bound in terms of actual gradients. -/
theorem gradient_upper {μ L h R : ℝ} {f : E → ℝ} {g : E → E} (hf : SmoothSC μ L f g)
    (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hL : 0 < L) (hh : 0 ≤ h) (hh2 : h ≤ 2)
    {s x : E} (hmin : ∀ y, f s ≤ f y) (hx : ‖x-s‖ ≤ R) (n : ℕ) :
    ‖g (run (h/L) g x n)‖ ≤ L*R*curve n h (μ/L) :=
  upper hf.curv hμ hμL hL hh hh2 hmin hx n

/-- Attainment with the very same L, μ, R, h and n. -/
theorem gradient_attained {μ L h R : ℝ}
    (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hL : 0 < L) (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hR : 0 ≤ R) (n : ℕ) :
    ∃ f g : ℝ → ℝ, SmoothSC μ L f g ∧ (∀ y, f 0 ≤ f y) ∧ ‖R-0‖ ≤ R ∧
      ‖g (run (h/L) g R n)‖ = L*R*curve n h (μ/L) := by
  obtain ⟨f,g,hf,hmin,hd,he⟩ := attained hμ hμL hL hh hh2 hR n
  exact ⟨f,g,hf.smooth hμ hL,hmin,hd,he⟩

end THG
