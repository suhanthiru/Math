import THG.Printed
import Mathlib.Analysis.Convex.Strong

/-! A statement of Conjecture 3 using only standard mathlib definitions
in its type. The two auxiliary lemmas identify first-order strong
convexity with the secant inequality and recursion with function iteration. -/
noncomputable section
set_option maxHeartbeats 2400000
open scoped RealInnerProductSpace Topology Gradient
open Filter InnerProductSpace
namespace THG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem firstOrder_iff_strong {μ : ℝ} {f : E → ℝ} (hf : Differentiable ℝ f) :
    (∀ x y : E, μ*‖x-y‖^2 ≤ 2*(f x-f y-⟪∇ f y,x-y⟫)) ↔
    StrongConvexOn Set.univ μ f := by
  constructor
  · intro lower
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    let z := a • x + b • y
    have e₁ : x-z = b • (x-y) := by
      unfold z
      rw [show b = 1-a by linarith]
      module
    have e₂ : y-z = (-a) • (x-y) := by
      unfold z
      rw [show b = 1-a by linarith]
      module
    have left := mul_le_mul_of_nonneg_left (lower x z) ha
    have right := mul_le_mul_of_nonneg_left (lower y z) hb
    rw [e₁,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_right] at left
    rw [e₂,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_right] at right
    change f z ≤ a * f x + b * f y - a*b*(μ/2*‖x-y‖^2)
    rw [show b = 1-a by linarith] at left right ⊢
    linarith only [left,right]
  · intro sc x y
    let d := x-y
    let z := fun t : ℝ => y + t • d
    have z0 : z 0 = y := by simp [z]
    have dz : HasDerivAt z d 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add y)
    have df : HasDerivAt (fun t => f (z t)) ⟪∇ f y,d⟫ 0 := by
      simpa only [toDual_apply,Function.comp_def,z0] using
        (hf (z 0)).hasGradientAt.hasFDerivAt.comp_hasDerivAt (0:ℝ) dz
    let M := μ/2 * ‖x-y‖^2
    have cap : Tendsto (fun t : ℝ => f x - f y - (1-t)*M)
        (𝓝[>] 0) (𝓝 (f x - f y - (1-(0:ℝ))*M)) := by
      exact (show Continuous (fun t : ℝ => f x - f y - (1-t)*M) by fun_prop).continuousWithinAt
    have inequality : ⟪∇ f y,d⟫ ≤ f x - f y - (1-(0:ℝ))*M := by
      apply le_of_tendsto_of_tendsto df.tendsto_slope_zero_right cap
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
        (show (0:ℝ) < 1 by norm_num))] with t ht h1
      change 0 < t at ht
      change t < 1 at h1
      have sec := sc.2 (Set.mem_univ x) (Set.mem_univ y) ht.le (sub_nonneg.mpr h1.le)
        (show t+(1-t)=1 by ring)
      change f (t • x+(1-t) • y) ≤ t*f x + (1-t)*f y - t*(1-t)*M at sec
      have zt : z t = t • x + (1-t) • y := by unfold z d; module
      rw [zero_add,z0,zt,smul_eq_mul,inv_mul_le_iff₀ ht]
      linarith only [sec]
    unfold d M at inequality
    linarith only [inequality]

omit [CompleteSpace E] in
theorem run_iterate (g : E → E) (x : E) (γ : ℝ) (n : ℕ) :
    run γ g x n = (fun y => y - γ • g y)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, Function.iterate_succ_apply']

/-- Sharp norm, with the original fraction and ordinary mathlib predicates.
No definition from this project occurs in the statement. -/
theorem textbook (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H] {μ L h R : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L)
    (hL : 0 < L) (hh : 0 ≤ h) (hh2 : h ≤ 2) (hR : 0 ≤ R) {n : ℕ} (hn : 0 < n) :
    let κ := μ / L
    let P := if κ = 0 then 1/(1+n*h) else
      if 1-κ*h = 0 then 0 else κ/(κ-1+((1-κ*h)⁻¹)^n)
    IsGreatest {v : ℝ | ∃ (f : H → ℝ) (s x : H),
      Differentiable ℝ f ∧ StrongConvexOn Set.univ μ f ∧
      (∀ y z, ‖∇ f y - ∇ f z‖ ≤ L*‖y-z‖) ∧
      (∀ y, f s ≤ f y) ∧ ‖x-s‖ ≤ R ∧
      ‖∇ f ((fun y => y - (h/L) • ∇ f y)^[n] x)‖ = v}
      (L*R*max P (|1-h|^n)) := by
  have res := conjecture_three H hμ hμL hL hh hh2 hR hn
  refine ⟨?_,?_⟩
  · obtain ⟨f,g,s,x,hf,hmin,hx,val⟩ := res.1
    have eg : ∇ f = g := funext fun y => (hf.1 y).gradient
    have hd : Differentiable ℝ f := fun y => (hf.1 y).differentiableAt
    refine ⟨f,s,x,hd,(firstOrder_iff_strong hd).mp ?_,?_,hmin,hx,?_⟩
    · rw [eg]
      exact hf.2.2
    · rw [eg]
      exact hf.2.1
    · rw [eg,← run_iterate]
      exact val
  · rintro v ⟨f,s,x,hd,hs,hl,hmin,hx,hval⟩
    apply res.2
    refine ⟨f,∇ f,s,x,⟨fun y => (hd y).hasGradientAt,hl,
      (firstOrder_iff_strong hd).mpr hs⟩,hmin,hx,?_⟩
    rw [run_iterate]
    exact hval

end THG
