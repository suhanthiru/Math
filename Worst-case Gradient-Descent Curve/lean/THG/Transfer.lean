import THG.History

/-! Moving the upper curvature back and using the distance budget. -/
noncomputable section
set_option maxHeartbeats 2000000
open Finset
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def loss (p : ℝ) (g : ℕ → E) (j : ℕ) :=
  p*ws p (fun i => ‖g i‖^2) j - S p j*t p j*‖g j‖^2

omit [InnerProductSpace ℝ E] in
theorem loss_nonneg {p : ℝ} (hp : 0 < p) {g : ℕ → E}
    (dec : ∀ i, ‖g (i+1)‖^2 ≤ p^2*‖g i‖^2) (j : ℕ) :
    0 ≤ loss p g j := by
  induction j with
  | zero => simp [loss,ws]
  | succ j ih =>
    have diff : loss p g (j+1)-loss p g j =
        w p j*S p (j+1)*(p^2*‖g j‖^2-‖g (j+1)‖^2) := by
      unfold loss ws
      rw [sum_range_succ, ← t_succ hp j, show t p (j+1) = w p j from rfl,
        show S p j = p*S p (j+1)-1 by linarith [S_succ hp j]]
      ring
    exact ih.trans (sub_nonneg.mp (diff.symm ▸ mul_nonneg
      (mul_nonneg (w_pos hp _).le (S_nonneg hp _)) (sub_nonneg.mpr (dec j))))

omit [InnerProductSpace ℝ E] in
theorem transfer {p r R : ℝ} {n : ℕ} (h : Balanced p R n) (hb : 0 < p+r)
    (hr : r ≤ R) {f : ℕ → ℝ} {g : ℕ → E}
    (dec : ∀ i, ‖g (i+1)‖^2 ≤ p^2*‖g i‖^2) (hist : 0 ≤ history p R f g n) :
    0 ≤ history p r f g n := by
  have e : (p+R)*history p r f g n =
      (p+r)*history p R f g n + (R-r)*loss p g n := by
    unfold history loss a t
    rw [← S_closed h.p0]
    ring
  apply nonneg_of_mul_nonneg_right _ h.b0
  rw [e]
  exact add_nonneg (mul_nonneg hb.le hist)
    (mul_nonneg (sub_nonneg.mpr hr) (loss_nonneg h.p0 dec n))

theorem distance {p r : ℝ} (hp : 0 < p)
    {x g : ℕ → E} {f : ℕ → ℝ}
    (step : ∀ i, x (i+1) = x i-g i)
    (star : ∀ i, 0 ≤ I p r 0 (x i) 0 (g i) 0 (f i)) (n : ℕ) :
    (1+r)*t p n*‖x n‖^2 + 2*(p+r)*ws p f n - r*ws p (fun i => ‖g i‖^2) n ≤
    (1+r)*‖x 0‖^2 := by
  induction n with
  | zero => simp [ws]
  | succ i ih =>
    have curr := star i
    rw [show I p r 0 (x i) 0 (g i) 0 (f i) =
        (1+r)*(p*‖x i‖^2-‖x i-g i‖^2)-2*(p+r)*f i+r*‖g i‖^2 by
          linarith only [star_I p r (x i) (g i) (f i)]] at curr
    rw [← t_succ hp i] at ih
    unfold ws at ih ⊢
    rw [sum_range_succ,sum_range_succ,step,show t p (i+1) = w p i from rfl]
    rw [show t p (i+1) = w p i from rfl] at ih
    linarith only [ih,mul_nonneg (w_pos hp i).le curr]

theorem joint {p r : ℝ} (hp : 0 < p) (hb : 0 < p+r) (hr : 0 < 1+r)
    {x g : ℕ → E} {f : ℕ → ℝ} {n : ℕ}
    (step : ∀ i, x (i+1) = x i-g i)
    (star : ∀ i, 0 ≤ I p r 0 (x i) 0 (g i) 0 (f i))
    (hist : 0 ≤ history p r f g n)
    (gf : ‖g n‖^2 ≤ 2*(1+r)*f n) (gx : ‖g n‖^2 ≤ (1+r)^2*‖x n‖^2) :
    ‖g n‖ ≤ (a p r n)⁻¹*((1+r)*‖x 0‖) := by
  have dist := distance hp step star n
  have ss := S_nonneg hp n
  have tp : 0 ≤ t p n := by unfold t; positivity
  have eq : (a p r n)^2 = t p n + (p+r)*S p n + (1+r)*S p n*a p r n := by
    unfold a t
    rw [← S_closed hp]
    ring
  have ha : 0 < a p r n := add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hr.le ss)
  rw [le_inv_mul_iff₀ ha]
  apply (sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg _))
    (mul_nonneg hr.le (norm_nonneg _))).mp
  rw [mul_pow,mul_pow,eq]
  unfold history at hist
  linarith only [mul_le_mul_of_nonneg_left dist hr.le, mul_nonneg hr.le hist,
    mul_le_mul_of_nonneg_left gf (mul_nonneg hb.le ss),
    mul_le_mul_of_nonneg_left gx tp]

end THG
