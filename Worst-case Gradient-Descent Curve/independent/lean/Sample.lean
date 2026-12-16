import Dyadic

/-! Extract every ordered interpolation inequality by completing the
square once. The step, gradient and value are scaled together. -/
noncomputable section
set_option maxHeartbeats 2400000
open scoped RealInnerProductSpace Gradient
namespace CheckGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ L : ℝ} {f : E → ℝ}

def remainder (μ L : ℝ) (f : E → ℝ) (x y : E) : ℝ :=
  (L-μ)*(err f x y - μ*‖x-y‖^2)-‖∇ f x-∇ f y-μ • (x-y)‖^2

theorem square (μ L : ℝ) (f : E → ℝ) (x y z : E) :
    remainder μ L f x y +
    ‖∇ f x-∇ f y-μ • (x-y)+(L-μ) • (z-x)‖^2 =
    (L-μ)*((err f z y-μ*‖z-y‖^2)+(L*‖z-x‖^2-err f z x)) := by
  unfold remainder err
  jet_expand
  ring

theorem nonnegative (hμ : 0 ≤ μ) (hm : μ < L) (hd : Differentiable ℝ f)
    (hs : StrongConvexOn Set.univ μ f)
    (hl : ∀ x y, ‖∇ f x-∇ f y‖ ≤ L*‖x-y‖) (x y : E) :
    0 ≤ remainder μ L f x y := by
  let u := ∇ f x-∇ f y-μ • (x-y)
  let z := x - (L-μ)⁻¹ • u
  have pos := sub_pos.mpr hm
  have hz : u+(L-μ) • (z-x) = 0 := by
    rw [show z-x = -((L-μ)⁻¹ • u) by unfold z; module,smul_neg,smul_smul,
      mul_inv_cancel₀ pos.ne',one_smul,add_neg_cancel]
  have e := square μ L f x y z
  unfold u at hz
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at e
  rw [e]
  exact mul_nonneg pos.le (add_nonneg
    (sub_nonneg.mpr (models hμ hd hs hl z y).1) (sub_nonneg.mpr (models hμ hd hs hl z x).2))

def sample (f : E → ℝ) (s : E) (γ : ℝ) (x : E) : Jet E :=
  ⟨x-s,γ • ∇ f x,γ*(f x-f s)⟩

theorem scaling (μ L γ : ℝ) (f : E → ℝ) (s x y : E) :
    slack (1-γ*μ) (γ*L-1) (sample f s γ x) (sample f s γ y) =
    γ^2*remainder μ L f x y := by
  unfold slack U remainder err
  simp only [sample,sub_sub_sub_cancel_right]
  jet_expand
  ring

theorem scaling_exact {h : ℝ} (hμ : 0 ≤ μ) (hm : μ < L) (hd : Differentiable ℝ f)
    (hs : StrongConvexOn Set.univ μ f)
    (hl : ∀ x y, ‖∇ f x-∇ f y‖ ≤ L*‖x-y‖) (s x y : E) :
    0 ≤ slack (1-μ/L*h) (h-1) (sample f s (h/L) x) (sample f s (h/L) y) := by
  have hL := hμ.trans_lt hm
  have k := scaling μ L (h/L) f s x y
  rw [div_mul_cancel₀ h hL.ne',show h/L*μ=μ/L*h by ring] at k
  rw [k]
  exact mul_nonneg (sq_nonneg _) (nonnegative hμ hm hd hs hl x y)

theorem at_zero {s : E} (hd : Differentiable ℝ f) (hs : ∀ y, f s ≤ f y) :
    ∇ f s = 0 := by
  symm
  apply Referee.only_gradient hd
  refine ⟨Set.mem_univ _,fun y _ => ?_⟩
  simpa only [inner_zero_left,add_zero] using hs y

theorem origin_eq {s : E} (hd : Differentiable ℝ f) (hs : ∀ y, f s ≤ f y) (γ : ℝ) :
    sample f s γ s = origin := by
  simp [sample,at_zero hd hs,origin]

theorem generates {h : ℝ} {s : E} {X : ℕ → E} {n : ℕ}
    (update : ∀ i < n, X (i+1) = X i-(h/L) • ∇ f (X i)) :
    Walk (fun i => sample f s (h/L) (X i)) n := by
  intro i hi
  simp only [sample, update i hi]
  module

end CheckGD
