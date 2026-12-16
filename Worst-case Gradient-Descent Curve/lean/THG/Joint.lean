import THG.Gradient

/-! The normalized joint estimate before discarding the terminal information. -/
noncomputable section
set_option maxHeartbeats 3000000
open scoped RealInnerProductSpace
namespace THG

theorem up_when_active {p r : ℝ} {n : ℕ} (hn : 0 < n) (hp : 0 < p) (hp1 : p ≤ 1)
    (hr : 0 < 1+r) (act : |r|^n ≤ prog p r n) :
    ∃ R, Balanced p R n ∧ r ≤ R := by
  by_cases hr0 : r ≤ 0
  · obtain ⟨R,h,hR⟩ := balance_up hn hp hp1 (le_refl 0) hp.le
      (by simp [zero_pow hn.ne'])
    exact ⟨R,h,hr0.trans hR⟩
  have h0 := lt_of_not_ge hr0
  rw [prog_eq hp,abs_of_pos h0] at act
  have ha : 0 < a p r n := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hr.le (S_nonneg hp n))
  have gate : r^n*a p r n ≤ 1 := by
    apply (le_div_iff₀ ha).mp
    simpa only [one_div] using act
  have hpr : r ≤ p := by
    by_contra! bad
    have h1 : a p p n ≤ a p r n := by
      unfold a
      linarith only [mul_le_mul_of_nonneg_right bad.le (S_nonneg hp n)]
    have hs := (mul_le_mul_of_nonneg_left h1 (pow_pos hp n).le).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le bad.le n) ha.le)
    exact (diagonal hp hn).not_ge (hs.trans gate)
  exact balance_up hn hp hp1 h0.le hpr gate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_joint {p r : ℝ} {n : ℕ} (hn : 0 < n) (hp : 0 < p) (hp1 : p ≤ 1)
    (hb : 0 < p+r) (act : |r|^n ≤ prog p r n)
    {f : E → ℝ} {G : E → E} (hf : Models p r f G) (f0 : f 0 = 0) (g0 : G 0 = 0)
    (x : ℕ → E) (step : ∀ i, x (i+1) = x i-G (x i)) :
    (1+r)*t p n*‖x n‖^2 + 2*(p+r)*S p n*f (x n) + S p n*a p r n*‖G (x n)‖^2 ≤
    (1+r)*‖x 0‖^2 := by
  obtain ⟨R,h,hR⟩ := up_when_active hn hp hp1 (by linarith) act
  have qi := interp hf hb
  have hq := interp (models_relax hf le_rfl hR) h.b0
  have hist := h.inequality (x := x) (g := fun i => G (x i)) (f := fun i => f (x i))
    step (fun i j => hq (x i) (x j))
  have dec : ∀ i, ‖G (x (i+1))‖^2 ≤ p^2*‖G (x i)‖^2 := by
    intro i
    have e1 := qi (x i) (x (i+1))
    have e2 := qi (x (i+1)) (x i)
    rw [step i] at e1 e2 ⊢
    exact contraction hp hb (hR.trans h.rp.le) e1 e2
  have H := transfer h hb hR dec hist
  have star : ∀ i, 0 ≤ I p r 0 (x i) 0 (G (x i)) 0 (f (x i)) := by
    intro i
    simpa only [f0,g0] using qi 0 (x i)
  have dist := distance hp (x := x) (g := fun i => G (x i)) (f := fun i => f (x i))
    step star n
  unfold history at H
  linarith only [H,dist]

theorem joint_one {κ h : ℝ} {n : ℕ} {f : E → ℝ} {g : E → E}
    (hf : Curv κ 1 f g) (hk : 0 ≤ κ) (hk1 : κ < 1) (hh : 0 < h) (hn : 0 < n)
    (hp : 0 < 1-κ*h) (act : |h-1|^n ≤ prog (1-κ*h) (h-1) n)
    {s x : E} (hmin : ∀ y, f s ≤ f y) :
    let p := 1-κ*h
    let z := run h g x n
    t p n*‖z-s‖^2 + 2*(p+(h-1))*S p n*(f z-f s) +
      h*S p n*a p (h-1) n*‖g z‖^2 ≤ ‖x-s‖^2 := by
  dsimp only
  have gs := stationary hf zero_lt_one hmin
  let X := run h g x
  let Y := fun i => X i-s
  have step : ∀ i, Y (i+1) = Y i - h • g (Y i+s) := by
    intro i
    unfold Y
    rw [show X (i+1) = X i-h • g (X i) from rfl,sub_add_cancel,sub_right_comm]
  have hf1 := rescale hf zero_lt_one hh s
  simp only [div_one] at hf1
  have hb : 0 < 1-κ*h+(h-1) := by linarith [mul_lt_mul_of_pos_right hk1 hh]
  have H := unit_joint hn hp (sub_le_self _ (by positivity)) hb act hf1
    (by simp) (by simp [gs]) Y step
  rw [show 1+(h-1)=h by ring,show Y n+s = X n by simp [Y],norm_smul,Real.norm_eq_abs,
    abs_of_pos hh,show Y 0 = x-s by rfl] at H
  apply le_of_mul_le_mul_left _ hh
  change h*(t (1-κ*h) n*‖Y n‖^2 + 2*(1-κ*h+(h-1))*S (1-κ*h) n*(f (X n)-f s) +
    h*S (1-κ*h) n*a (1-κ*h) (h-1) n*‖g (X n)‖^2) ≤ h*‖x-s‖^2
  linarith only [H]

end THG
