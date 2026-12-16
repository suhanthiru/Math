import AuditSource
import JetAlgebra

/-!
A joint dyadic argument for the two tangent bounds. Only gradients on
the given line segment are needed. Strong convexity at midpoints drives
one side, the Lipschitz slope bound the other.
-/
noncomputable section
set_option maxHeartbeats 2300000
open scoped RealInnerProductSpace Gradient Topology
open Filter
namespace CheckGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ L : ℝ} {f : E → ℝ}

def err (f : E → ℝ) (x y : E) : ℝ := 2*(f x - f y - ⟪∇ f y,x-y⟫)

theorem dyadic (hμ : 0 ≤ μ) (hd : Differentiable ℝ f)
    (hs : StrongConvexOn Set.univ μ f)
    (hl : ∀ x y, ‖∇ f x-∇ f y‖ ≤ L*‖x-y‖)
    (j : ℕ) (x y : E) :
    (1-(1/2:ℝ)^j)*μ*‖x-y‖^2 ≤ err f x y ∧
    err f x y ≤ (1+(1/2:ℝ)^j)*L*‖x-y‖^2 := by
  induction j generalizing x y with
  | zero =>
    have sup (a b : E) := (Referee.from_gradient hd (strongConvexOn_zero.mp (hs.mono hμ)) b).2 a
      (Set.mem_univ _)
    have hi := sup y x
    rw [show y-x = -(x-y) by module,inner_neg_right] at hi
    have ip := (real_inner_le_norm (∇ f x - ∇ f y) (x-y)).trans
      (mul_le_mul_of_nonneg_right (hl x y) (norm_nonneg _))
    rw [inner_sub_left] at ip
    unfold err
    rw [pow_zero]
    constructor <;> linarith only [hi,ip,sup x y]
  | succ j ih =>
    let z := (1/2:ℝ) • x + (1/2:ℝ) • y
    have a : x-z = (1/2:ℝ) • (x-y) := by unfold z; module
    have b : z-y = (1/2:ℝ) • (x-y) := by unfold z; module
    have e := hs.2 (Set.mem_univ x) (Set.mem_univ y)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)
    change f z ≤ (1/2)*f x+(1/2)*f y-(1/2)*(1/2)*(μ/2*‖x-y‖^2) at e
    have h1 := ih x z
    have h2 := ih z y
    have ip := (real_inner_le_norm (∇ f z-∇ f y) (x-z)).trans
        (mul_le_mul_of_nonneg_right (hl z y) (norm_nonneg (x-z)))
    unfold err at h1 h2 ⊢
    rw [inner_sub_left] at ip
    simp only [a,b,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (show (0:ℝ)<1/2 by norm_num)] at h1 h2 ip
    rw [pow_succ]
    constructor
    · linarith only [e,h2.1]
    · linarith only [h1.2,h2.2,ip]

theorem models (hμ : 0 ≤ μ) (hd : Differentiable ℝ f)
    (hs : StrongConvexOn Set.univ μ f)
    (hl : ∀ x y, ‖∇ f x-∇ f y‖ ≤ L*‖x-y‖) (x y : E) :
    μ*‖x-y‖^2 ≤ err f x y ∧ err f x y ≤ L*‖x-y‖^2 := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have m1 : Tendsto (fun j : ℕ => (1-(1/2:ℝ)^j)*μ*‖x-y‖^2) atTop
      (𝓝 (μ*‖x-y‖^2)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub lim).mul_const μ).mul_const (‖x-y‖^2)
  have m2 : Tendsto (fun j : ℕ => (1+(1/2:ℝ)^j)*L*‖x-y‖^2) atTop
      (𝓝 (L*‖x-y‖^2)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add lim).mul_const L).mul_const (‖x-y‖^2)
  exact ⟨le_of_tendsto m1 (Eventually.of_forall fun j => (dyadic hμ hd hs hl j x y).1),
    ge_of_tendsto m2 (Eventually.of_forall fun j => (dyadic hμ hd hs hl j x y).2)⟩

end CheckGD
