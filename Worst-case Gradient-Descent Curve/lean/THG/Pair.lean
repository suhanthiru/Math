import THG.Gradient

/-! The two end-point interpolation inequalities retain a scalar displacement.
The full attainable region is described without any inverse square roots. -/
noncomputable section
set_option maxHeartbeats 3200000
open scoped RealInnerProductSpace
namespace THG

/-- Normalized value-gradient pairs. phi = f_N - f_* and q = norm of gradient,
both in units with L = 1. -/
def Region (a β R q φ : ℝ) : Prop :=
  0 ≤ q ∧ ∃ z : ℝ, 0 ≤ z ∧ z+a*q ≤ R ∧ β*z ≤ q ∧
             2*φ = q^2 + 2*q*z - β*z^2

theorem scalar_compare {a β R q φ D : ℝ}
    (ha : 0 < a) (hb : 0 ≤ β) (hr : 0 ≤ R) (hq : 0 ≤ q) (hd : 0 ≤ D)
    (lo : β*D^2 ≤ 2*φ-q^2) (hi : 2*φ-q^2 ≤ 2*q*D-β*D^2)
    (budget : (1+β*a)*D^2 + a*(2*φ-q^2) + a^2*q^2 ≤ R^2) :
    Region a β R q φ := by
  have cap : β*D ≤ q := by
    rcases hd.eq_or_lt with eq|pos
    · rw [← eq,mul_zero]
      exact hq
    · apply le_of_mul_le_mul_right _ pos
      linarith only [lo,hi]
  let f := fun z : ℝ => 2*q*z-β*z^2
  have cont : Continuous f := by unfold f; fun_prop
  have ha0 : f 0 ≤ 2*φ-q^2 := by
    rw [show f 0 = 0 by simp [f]]
    exact le_trans (mul_nonneg hb (sq_nonneg _)) lo
  obtain ⟨z,⟨hz,hzd⟩,eq⟩ := intermediate_value_Icc hd cont.continuousOn
    (show 2*φ-q^2 ∈ Set.Icc (f 0) (f D) from ⟨ha0,hi⟩)
  unfold f at eq
  refine ⟨hq,z,hz,?_,(mul_le_mul_of_nonneg_left hzd hb).trans cap,by linarith only [eq]⟩
  apply (sq_le_sq₀ (add_nonneg hz (mul_nonneg ha.le hq)) hr).mp
  have compare := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzd 2)
    (show 0 ≤ 1+β*a by positivity)
  linarith only [budget,compare,congrArg (fun v => a*v) eq]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem last_slacks {κ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : Curv κ 1 f g) (hk1 : κ < 1) {s : E} (hs : g s = 0) (x : E) :
    let z := x-s-g x
    let B := 2*(f x-f s)-‖g x‖^2
    κ/(1-κ)*‖z‖^2 ≤ B ∧ B ≤ 2*⟪g x,z⟫-κ/(1-κ)*‖z‖^2 := by
  dsimp only
  have hp := sub_pos.mpr hk1
  have i := interp (hf.relaxed le_rfl le_rfl) (by linarith)
  have hw := i x s
  have hb := i s x
  rw [hs] at hw hb
  have e1 : I (1-κ) (1-1) x s (g x) 0 (f x) (f s) =
      (1-κ)*((2*(f x-f s)-‖g x‖^2) - κ/(1-κ)*‖x-s-g x‖^2) := by
    unfold I
    ip_norm
    field_simp
    ring
  have e2 : I (1-κ) (1-1) s x 0 (g x) (f s) (f x) =
      (1-κ)*(2*⟪g x,x-s-g x⟫-κ/(1-κ)*‖x-s-g x‖^2-(2*(f x-f s)-‖g x‖^2)) := by
    unfold I
    ip_norm
    field_simp
    ring
  rw [e1] at hw
  rw [e2] at hb
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hw hp),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hb hp)⟩

theorem convert_budget {κ h : ℝ} {n : ℕ} {v g : E} {φ R : ℝ}
    (hk1 : κ < 1) (hp : 0 < 1-κ*h)
    (hi : 2*φ-‖g‖^2 ≤ 2*⟪g,v-g⟫-κ/(1-κ)*‖v-g‖^2)
    (budget : t (1-κ*h) n*‖v‖^2 + 2*(1-κ*h+(h-1))*S (1-κ*h) n*φ +
      h*S (1-κ*h) n*a (1-κ*h) (h-1) n*‖g‖^2 ≤ R^2) :
    let A := a (1-κ*h) (h-1) n
    (1+κ/(1-κ)*A)*‖v-g‖^2 + A*(2*φ-‖g‖^2) + A^2*‖g‖^2 ≤ R^2 := by
  let p := 1-κ*h
  let A := a p (h-1) n
  have ht : 0 < t p n := by unfold t p; positivity
  have hn : 0 < 1-κ := sub_pos.mpr hk1
  have eq :
      t p n*‖v‖^2 + 2*(p+(h-1))*S p n*φ + h*S p n*A*‖g‖^2 =
      (1+κ/(1-κ)*A)*‖v-g‖^2 + A*(2*φ-‖g‖^2)+A^2*‖g‖^2 +
        t p n*(2*⟪g,v-g⟫-κ/(1-κ)*‖v-g‖^2-(2*φ-‖g‖^2)) := by
    unfold t A a p
    rw [← S_closed hp]
    ip_norm
    field_simp
    ring
  apply le_trans _ budget
  rw [eq]
  exact le_add_of_nonneg_right (mul_nonneg ht.le (sub_nonneg.mpr hi))

end THG
