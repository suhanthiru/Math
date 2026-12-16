import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Local identities for unit-step GD.  Lower and upper curvature bounds
are 1-p and 1+r.  The interpolation slack includes a factor p+r. -/

set_option maxHeartbeats 2400000
open scoped RealInnerProductSpace
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global first-order quadratic models, in unit-step coordinates. -/
def Models (p r : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x y, (1-p)*‖x-y‖^2 ≤ 2*(f x - f y - ⟪g y,x-y⟫) ∧
          2*(f x - f y - ⟪g y,x-y⟫) ≤ (1+r)*‖x-y‖^2

def I (p r : ℝ) (x y u v : E) (a c : ℝ) : ℝ :=
  (p+r)*(2*(a-c-⟪v,x-y⟫) - (1-p)*‖x-y‖^2) -
    ‖(u-v)-(1-p) • (x-y)‖^2

def V (r : ℝ) (x y u v : E) := (1+r) • (x-y) - (u-v)
def U (p : ℝ) (x y u v : E) := (u-v) - (1-p) • (x-y)

macro "ip_norm" : tactic =>
  `(tactic| simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_zero_left, inner_zero_right, real_inner_comm])

theorem models_relax {p r P R : ℝ} {f : E → ℝ} {g : E → E}
    (hf : Models p r f g) (hp : p ≤ P) (hr : r ≤ R) : Models P R f g := by
  intro x y
  obtain ⟨a,b⟩ := hf x y
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) a,
    le_trans b (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

theorem interp {p r : ℝ} {f : E → ℝ} {g : E → E}
    (hf : Models p r f g) (hb : 0 < p+r) (x y : E) :
    0 ≤ I p r x y (g x) (g y) (f x) (f y) := by
  let u := U p x y (g x) (g y)
  let z := x - (p+r)⁻¹ • u
  have hlow := (hf z y).1
  have hupp := (hf z x).2
  have eval :
      I p r x y (g x) (g y) (f x) (f y) =
      (p+r)*((2*(f z-f y-⟪g y,z-y⟫) - (1-p)*‖z-y‖^2) +
             ((1+r)*‖z-x‖^2 - 2*(f z-f x-⟪g x,z-x⟫))) := by
    dsimp [I, z, u, U]
    ip_norm
    field_simp
    ring
  rw [eval]
  exact mul_nonneg hb.le (add_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hupp))

theorem split_I (p r : ℝ) (x y z u v w : E) (a c d : ℝ) :
    I p r x z u w a d =
      I p r x y u v a c + I p r y z v w c d +
      2*⟪V r x y u v,U p y z v w⟫ := by
  unfold I V U
  ip_norm
  ring

theorem pair_I (p r : ℝ) (x y u v : E) (a c : ℝ) :
    I p r x y u v a c + I p r y x v u c a =
      2*⟪V r x y u v,U p x y u v⟫ := by
  unfold I V U
  ip_norm
  ring

theorem step_V (r : ℝ) (x u v : E) :
    V r x (x-u) u v = r • u + v := by unfold V; module

theorem step_U (p : ℝ) (x u v : E) :
    U p x (x-u) u v = p • u - v := by unfold U; module

theorem step_I (p r : ℝ) (x u v : E) (a c : ℝ) :
    I p r x (x-u) u v a c =
    (p+r)*(2*(a-c) + (r-1)*‖u‖^2) - ‖r • u + v‖^2 := by
  unfold I
  ip_norm
  ring

theorem star_I (p r : ℝ) (x u : E) (a : ℝ) :
    (1+r)*(p*‖x‖^2-‖x-u‖^2) =
    I p r 0 x 0 u 0 a + 2*(p+r)*a - r*‖u‖^2 := by
  unfold I
  ip_norm
  ring

theorem contraction {p r : ℝ} {x u v : E} {a c : ℝ}
    (hp : 0 < p) (hb : 0 < p+r) (hr : r ≤ p)
    (fw : 0 ≤ I p r x (x-u) u v a c) (bw : 0 ≤ I p r (x-u) x v u c a) :
    ‖v‖^2 ≤ p^2 * ‖u‖^2 := by
  have hh := add_nonneg fw bw
  rw [pair_I, step_V, step_U] at hh
  have alg : (p+r)*(p^2*‖u‖^2-‖v‖^2) =
      p*(2*⟪r • u + v,p • u - v⟫) + (p-r)*‖p • u-v‖^2 := by
    ip_norm
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hb
  rw [alg]
  exact add_nonneg (mul_nonneg hp.le hh) (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _))

theorem terminal {p r : ℝ} {x u : E} {a : ℝ}
    (hp : p ≤ 1) (hb : 0 < p+r) (hr : 0 < 1+r)
    (fw : 0 ≤ I p r x 0 u 0 a 0) (bw : 0 ≤ I p r 0 x 0 u 0 a) :
    ‖u‖^2 ≤ 2*(1+r)*a ∧ ‖u‖^2 ≤ (1+r)^2*‖x‖^2 := by
  have h1 : (p+r)*(2*(1+r)*a-‖u‖^2) =
      (1+r)*I p r x 0 u 0 a 0 + (1-p)*‖(1+r) • x-u‖^2 := by
    unfold I
    ip_norm
    ring
  have h2 : (p+r)*((1+r)^2*‖x‖^2-‖u‖^2) =
      (1+r)*(I p r x 0 u 0 a 0 + I p r 0 x 0 u 0 a) +
      (p+r+2*(1-p))*‖(1+r) • x-u‖^2 := by
    unfold I
    ip_norm
    ring
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hb
    rw [h1]
    exact add_nonneg (mul_nonneg hr.le fw) (mul_nonneg (by linarith) (sq_nonneg _))
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hb
    rw [h2]
    exact add_nonneg (mul_nonneg hr.le (add_nonneg fw bw))
      (mul_nonneg (by linarith) (sq_nonneg _))

end THG
