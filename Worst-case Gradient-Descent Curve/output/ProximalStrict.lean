import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Local rigidity of the proximal gap estimate. This file depends only on
mathlib. The application to an actual trajectory also needs the terminal
budget in the proof of Theorem 6 of the submission. Here the minimizer is
at zero, the objective value is arbitrary, and the penalty incorporates the factor λ.
-/
noncomputable section
set_option maxHeartbeats 2400000
open scoped RealInnerProductSpace Gradient Topology
open Filter InnerProductSpace
namespace ProximalStrict
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : E → ℝ} {w e : E} {β R a : ℝ}

/-- The surplus decomposes into a vector square and a support slack. -/
theorem deficit (w e : E) (a β G : ℝ) :
    (1+β*a)*‖w‖^2 + 2*a*G + a^2*‖e‖^2 - 2*a*(2+β*a)*G =
      ‖a • e - (1+β*a) • w‖^2 +
        2*a*(1+β*a)*(⟪e,w⟫ - β/2*‖w‖^2-G) := by
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

/-- A single ordinary Fréchet derivative suffices to exclude a second support. -/
theorem support_unique [CompleteSpace E] (hf : DifferentiableAt ℝ F 0)
    (v : E) (hs : ∀ z, F 0 + ⟪v,z⟫ ≤ F z) : v = ∇ F 0 := by
  let d := v - ∇ F 0
  let z := fun t : ℝ => t • d
  have dz : HasDerivAt z d 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const d
  have hz : z 0 = 0 := by simp [z]
  have hdz : DifferentiableAt ℝ F (z 0) := by rw [hz]; exact hf
  have slope : HasDerivAt (fun t : ℝ => F (t • d)) ⟪∇ F 0,d⟫ 0 := by
    simpa only [Function.comp_def,toDual_apply,hz] using
      hdz.hasGradientAt.hasFDerivAt.comp_hasDerivAt (0:ℝ) dz
  have bound : ⟪v,d⟫ ≤ ⟪∇ F 0,d⟫ := by
    apply ge_of_tendsto slope.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have lo := hs (t • d)
    rw [real_inner_smul_right] at lo
    rw [zero_add,zero_smul,smul_eq_mul,le_inv_mul_iff₀ ht]
    linarith only [lo]
  have hnorm : ‖v - ∇ F 0‖^2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left]
    exact sub_nonpos.mpr bound
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v-∇ F 0)]))

/-- Equality against the minimizer forces the pure quadratic contact. -/
theorem contact [CompleteSpace E] (hb : 0 ≤ β) (hf : DifferentiableAt ℝ F 0)
    (hmin : ∀ z, F 0 ≤ F z)
    (hs : ∀ z, F w + ⟪e,z-w⟫ + β/2*‖z-w‖^2 ≤ F z)
    (ht : ⟪e,w⟫ - β/2*‖w‖^2 - (F w-F 0) = 0) :
    e = β • w := by
  have low (z : E) : F 0 + ⟪e-β • w,z⟫ ≤ F z := by
    have hh := hs z
    rw [inner_sub_right, norm_sub_sq_real, real_inner_comm w z] at hh
    rw [inner_sub_left,real_inner_smul_left]
    linarith only [hh,ht,mul_nonneg hb (sq_nonneg ‖z‖)]
  have hzero : (0:E) = ∇ F 0 :=
    support_unique hf 0 (by intro z; simpa using hmin z)
  exact sub_eq_zero.mp ((support_unique hf (e-β • w) low).trans hzero.symm)

/-- Strict if the radius is positive, even when smoothness of the penalty
is assumed only at its minimizer. The budget is an explicit hypothesis. -/
theorem strict [CompleteSpace E] (hb : 0 ≤ β) (ha : 0 < a) (hr : 0 < R)
    (hf : DifferentiableAt ℝ F 0) (hmin : ∀ z, F 0 ≤ F z)
    (hs : ∀ z, F w + ⟪e,z-w⟫ + β/2*‖z-w‖^2 ≤ F z)
    (budget : (1+β*a)*‖w‖^2 + 2*a*(F w-F 0) + a^2*‖e‖^2 ≤ R^2) :
    2*a*(2+β*a)*(F w-F 0) < R^2 := by
  have slack : 0 ≤ ⟪e,w⟫ - β/2*‖w‖^2 - (F w-F 0) := by
    have h := hs 0
    rw [zero_sub,inner_neg_right,norm_neg] at h
    linarith only [h]
  have k : 0 < 2*a*(1+β*a) := by positivity
  have hn := sq_nonneg ‖a • e - (1+β*a) • w‖
  by_contra! opposite
  have eq : ⟪e,w⟫ - β/2*‖w‖^2 - (F w-F 0) = 0 := by
    apply le_antisymm _ slack
    apply le_of_mul_le_mul_left _ k
    rw [mul_zero]
    linarith only [hn,opposite,budget,deficit w e a β (F w-F 0)]
  have hnorm : ‖a • e - (1+β*a) • w‖^2 ≤ 0 := by
    linarith only [opposite,budget,deficit w e a β (F w-F 0),mul_nonneg k.le slack]
  have he := contact hb hf hmin hs eq
  rw [he,show a • (β • w) - (1+β*a) • w = -w by module,norm_neg] at hnorm
  have hw : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  rw [hw,sub_self,mul_zero] at opposite
  exact (sq_pos_of_pos hr).not_ge opposite

#print axioms ProximalStrict.deficit
#print axioms ProximalStrict.support_unique
#print axioms ProximalStrict.contact
#print axioms ProximalStrict.strict
end ProximalStrict
