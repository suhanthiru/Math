import THG.Upper
import THG.Saturation
import THG.Modes

/-! Equality in the joint bound, and relaxation of the two curvature parameters. -/
noncomputable section
set_option maxHeartbeats 3000000
open scoped RealInnerProductSpace
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem joint_tight {p r : ℝ} (hp : 0 < p) (hb : 0 < p+r) (hr : 0 < 1+r)
    {x g : ℕ → E} {f : ℕ → ℝ} {n : ℕ}
    (step : ∀ i, x (i+1) = x i-g i)
    (star : ∀ i, 0 ≤ I p r 0 (x i) 0 (g i) 0 (f i))
    (hist : 0 ≤ history p r f g n)
    (gf : ‖g n‖^2 ≤ 2*(1+r)*f n) (gx : ‖g n‖^2 ≤ (1+r)^2*‖x n‖^2)
    (att : ‖g n‖ = (a p r n)⁻¹*((1+r)*‖x 0‖)) :
    history p r f g n = 0 ∧ ‖g n‖^2 = (1+r)^2*‖x n‖^2 := by
  have dist := distance hp step star n
  have ss := S_nonneg hp n
  have tp : 0 < t p n := by unfold t; positivity
  have eq : (a p r n)^2 = t p n + (p+r)*S p n + (1+r)*S p n*a p r n := by
    unfold a t
    rw [← S_closed hp]
    ring
  have ha : 0 < a p r n := add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hr.le ss)
  have ea : a p r n*‖g n‖ = (1+r)*‖x 0‖ := by rw [att,mul_inv_cancel_left₀ ha.ne']
  have eq2 : (a p r n*‖g n‖)^2 = ((1+r)*‖x 0‖)^2 := congrArg (fun z : ℝ => z^2) ea
  rw [mul_pow,mul_pow,eq] at eq2
  have slack : (1+r)*history p r f g n +
      t p n*((1+r)^2*‖x n‖^2-‖g n‖^2) ≤ 0 := by
    unfold history
    linarith only [mul_le_mul_of_nonneg_left dist hr.le,eq2,
      mul_le_mul_of_nonneg_left gf (mul_nonneg hb.le ss)]
  constructor
  · apply le_antisymm _ hist
    exact nonpos_of_mul_nonpos_right (by
      linarith only [slack,mul_nonneg tp.le (sub_nonneg.mpr gx)]) hr
  · apply le_antisymm gx
    apply sub_nonpos.mp
    exact nonpos_of_mul_nonpos_right (by linarith only [slack,mul_nonneg hr.le hist]) tp

theorem terminal_tight {p r : ℝ} {x u : E} {a : ℝ}
    (hp : p ≤ 1) (hb : 0 < p+r) (hr : 0 < 1+r)
    (fw : 0 ≤ I p r x 0 u 0 a 0) (bw : 0 ≤ I p r 0 x 0 u 0 a)
    (he : ‖u‖^2 = (1+r)^2*‖x‖^2) : (1+r) • x = u := by
  have h2 : (p+r)*((1+r)^2*‖x‖^2-‖u‖^2) =
      (1+r)*(I p r x 0 u 0 a 0 + I p r 0 x 0 u 0 a) +
      (p+r+2*(1-p))*‖(1+r) • x-u‖^2 := by
    unfold I
    ip_norm
    ring
  rw [he,sub_self,mul_zero] at h2
  have hsq : ‖(1+r) • x-u‖^2 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by
      linarith only [h2,mul_nonneg hr.le (add_nonneg fw bw)])
      (show 0 < p+r+2*(1-p) by linarith)) (sq_nonneg _)
  exact sub_eq_zero.mp (by simpa using hsq)

omit [InnerProductSpace ℝ E] in
theorem transfer_tight {p r R : ℝ} {n : ℕ} (h : Balanced p R n) (hb : 0 < p+r)
    (hr : r ≤ R) {f : ℕ → ℝ} {g : ℕ → E}
    (dec : ∀ i, ‖g (i+1)‖^2 ≤ p^2*‖g i‖^2) (hist : 0 ≤ history p R f g n)
    (he : history p r f g n = 0) : history p R f g n = 0 := by
  have e : (p+R)*history p r f g n =
      (p+r)*history p R f g n + (R-r)*loss p g n := by
    unfold history loss a t
    rw [← S_closed h.p0]
    ring
  rw [he,mul_zero] at e
  apply le_antisymm _ hist
  exact nonpos_of_mul_nonpos_right (by
    linarith only [e,mul_nonneg (sub_nonneg.mpr hr) (loss_nonneg h.p0 dec n)]) hb

omit [InnerProductSpace ℝ E] in
private theorem zero_split {a b c d : ℝ} {v : E} (he : a*b+c*‖v‖^2=d*0)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) : b = 0 ∧ (0 < c → v = 0) := by
  rw [mul_zero] at he
  constructor
  · exact le_antisymm (nonpos_of_mul_nonpos_right
      (by linarith only [he,mul_nonneg hc (sq_nonneg ‖v‖)]) ha) hb
  intro h
  have hsq : ‖v‖^2 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith only [he,mul_nonneg ha.le hb]) h) (sq_nonneg _)
  simpa using hsq

theorem upper_tight {p r R : ℝ} {x y u v : E} {a c : ℝ}
    (hb : 0 < p+R) (hR : r ≤ R) (h : 0 ≤ I p r x y u v a c)
    (he : I p R x y u v a c = 0) :
    I p r x y u v a c = 0 ∧ (r < R → U p x y u v = 0) := by
  have hd : (p+R)*I p r x y u v a c + (R-r)*‖U p x y u v‖^2 =
      (p+r)*I p R x y u v a c := by
    unfold I U
    ring
  rw [he] at hd
  obtain ⟨h1,h2⟩ := zero_split hd hb h (sub_nonneg.mpr hR)
  exact ⟨h1,fun hlt => h2 (sub_pos.mpr hlt)⟩

theorem lower_tight {p r P : ℝ} {x y u v : E} {a c : ℝ}
    (hb : 0 < P+r) (hP : p ≤ P) (h : 0 ≤ I p r x y u v a c)
    (he : I P r x y u v a c = 0) :
    I p r x y u v a c = 0 ∧ (p < P → V r x y u v = 0) := by
  have hd : (P+r)*I p r x y u v a c + (P-p)*‖V r x y u v‖^2 =
      (p+r)*I P r x y u v a c := by
    unfold I V
    ip_norm
    ring
  rw [he] at hd
  obtain ⟨h1,h2⟩ := zero_split hd hb h (sub_nonneg.mpr hP)
  exact ⟨h1,fun hlt => h2 (sub_pos.mpr hlt)⟩

end THG
