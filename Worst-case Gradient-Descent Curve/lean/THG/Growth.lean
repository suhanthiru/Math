import THG.Printed
import THG.Switch

/-! The quadratic controls growth for h ≥ 2. This separate formula does not
extrapolate the rational expression past the conjectured domain. -/
noncomputable section
set_option maxHeartbeats 2600000
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def fullCurve (n : ℕ) (h κ : ℝ) :=
  if h ≤ 2 then curve n h κ else (h-1)^n

theorem growth_upper {μ L h R : ℝ} {f : E → ℝ} {g : E → E} (hf : SmoothSC μ L f g)
    (hμ : 0 ≤ μ) (hL : 0 < L) (hh : 2 ≤ h)
    {s x : E} (hmin : ∀ y, f s ≤ f y) (hx : ‖x-s‖ ≤ R) (n : ℕ) :
    ‖g (run (h/L) g x n)‖ ≤ L*R*(h-1)^n := by
  have gs := stationary hf.curv hL hmin
  have ease := initial hf.curv hμ hL gs
  have step (y : E) : ‖y-(h/L) • g y-s‖ ≤ (h-1)*‖y-s‖ := by
    have id : y-(h/L) • g y-s = y-(2/L) • g y-s - ((h-2)/L) • g y := by
      rw [sub_div]
      module
    rw [id]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hh) hL.le)]
    apply (add_le_add (distance_one hf.curv hμ hL (by norm_num : (0:ℝ) ≤ 2) le_rfl gs y)
      (mul_le_mul_of_nonneg_left (ease y) (div_nonneg (sub_nonneg.mpr hh) hL.le))).trans
    field_simp
    exact le_of_eq (by ring)
  have bound : ‖run (h/L) g x n-s‖ ≤ (h-1)^n*R := by
    induction n with
    | zero => simpa [run] using hx
    | succ n ih =>
      rw [run,pow_succ',mul_assoc]
      exact (step _).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  exact (ease _).trans ((mul_le_mul_of_nonneg_left bound hL.le).trans (le_of_eq (by ring)))

theorem sharp_all_steps (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [Nontrivial F] {μ L h R : ℝ} (hμ : 0 ≤ μ)
    (hμL : μ ≤ L) (hL : 0 < L) (hh : 0 ≤ h) (hR : 0 ≤ R) (n : ℕ) :
    IsGreatest {v : ℝ | ∃ (f : F → ℝ) (g : F → F) (s x : F),
      SmoothSC μ L f g ∧ (∀ y, f s ≤ f y) ∧ ‖x-s‖ ≤ R ∧
      ‖g (run (h/L) g x n)‖ = v} (L*R*fullCurve n h (μ/L)) := by
  unfold fullCurve
  split
  · exact sharp_space F hμ hμL hL hh (by assumption) hR n
  rename_i large
  have big : 2 ≤ h := le_of_not_ge large
  constructor
  · obtain ⟨z,hz⟩ := exists_ne (0:F)
    let e : F := ‖z‖⁻¹ • z
    have he : ‖e‖ = 1 := by
      rw [show e = ‖z‖⁻¹ • z by rfl,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    let x := R • e + (0:F)
    have dist : ‖x-0‖ = R := by
      simp [x,norm_smul,he,abs_of_nonneg hR]
    have hmin : ∀ y, quad L 0 ≤ quad L y := by
      intro y
      simp [quad]
      positivity
    refine ⟨liftF L e (quad L),liftG L e (dquad L),0,x,
      (lift_curv (quad_curv hμL) hμL he).smooth hμ hL,lift_min hL hmin he,dist.le,?_⟩
    unfold x
    rw [lift_run hL _ he (inner_zero_right e),lift_grad L _ he (inner_zero_right e),
      smul_zero,add_zero,norm_smul,he,mul_one,quad_final hL hR,
      abs_of_nonneg (by linarith : 0 ≤ h-1)]
  · rintro v ⟨f,g,s,x,hf,hm,hd,rfl⟩
    exact growth_upper hf hμ hL big hm hd n

theorem best_step {n : ℕ} {κ : ℝ} (hn : 0 < n) (hk : 0 ≤ κ) (hk1 : κ < 1) :
    ∃ H, 1 < H ∧ H < 2/(1+κ) ∧ Balanced (1-κ*H) (H-1) n ∧
      fullCurve n H κ = (H-1)^n ∧
      ∀ h : ℝ, 0 ≤ h → h ≠ H → fullCurve n H κ < fullCurve n h κ := by
  obtain ⟨H,h1,h2,bal,eq,strict⟩ := optimum hn hk hk1
  have H2 : H ≤ 2 := by linarith [bal.r1]
  have e : fullCurve n H κ = curve n H κ := if_pos H2
  refine ⟨H,h1,h2,bal,e.trans eq,?_⟩
  intro h hh hne
  rw [e,fullCurve]
  split
  · exact strict h hh hne
  · rw [eq]
    exact pow_lt_pow_left₀ (by linarith) bal.r0.le hn.ne'

theorem best_equal_curvature {n : ℕ} (hn : 0 < n) :
    fullCurve n 1 1 = 0 ∧ ∀ h : ℝ, 0 ≤ h → h ≠ 1 → 0 < fullCurve n h 1 := by
  constructor
  · simp [fullCurve,curve,rate,prog,zero_pow hn.ne']
  intro h _ ne
  rw [fullCurve]
  split
  · exact lt_of_lt_of_le (pow_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) n) (le_max_right _ _)
  · exact pow_pos (by linarith) n

end THG
