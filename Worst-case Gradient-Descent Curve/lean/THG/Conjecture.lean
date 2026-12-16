import THG.Upper

/-! The upper bound in the physical scaling of Conjecture 3. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped RealInnerProductSpace
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized two-branch formula, with both removable singularities filled. -/
def curve (n : ℕ) (h κ : ℝ) := rate (1-κ*h) (h-1) n

def run (γ : ℝ) (g : E → E) (start : E) : ℕ → E
  | 0 => start
  | i+1 => run γ g start i - γ • g (run γ g start i)

/-- Every step up to and including 2/L is nonexpansive relative to a minimizer. -/
theorem distance_one {μ L h : ℝ} {f : E → ℝ} {g : E → E} (hf : Curv μ L f g)
    (hμ : 0 ≤ μ) (hL : 0 < L) (hh : 0 ≤ h) (hh2 : h ≤ 2)
    {s : E} (gs : g s = 0) (x : E) :
    ‖x-(h/L) • g x-s‖ ≤ ‖x-s‖ := by
  have e : ‖x-(h/L) • g x-s‖^2 - ‖x-s‖^2 =
      -(h/L^2)*(2*(L*⟪g x,x-s⟫-‖g x‖^2)+(2-h)*‖g x‖^2) := by
    ip_norm
    field_simp
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply sub_nonpos.mp
  rw [e]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (coco hf hμ hL gs x)))
      (mul_nonneg (sub_nonneg.mpr hh2) (sq_nonneg _)))

/-- Exact upper bound. The initial point and minimizer need not be distinct. -/
theorem upper {μ L h R : ℝ} {f : E → ℝ} {g : E → E} (hf : Curv μ L f g)
    (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hL : 0 < L) (hh : 0 ≤ h) (hh2 : h ≤ 2)
    {s x : E} (hmin : ∀ y, f s ≤ f y) (hx : ‖x-s‖ ≤ R) (n : ℕ) :
    ‖g (run (h/L) g x n)‖ ≤ L*R*curve n h (μ/L) := by
  let X := run (h/L) g x
  have step : ∀ i, X (i+1) = X i - (h/L) • g (X i) := fun _ => rfl
  have gs := stationary hf hL hmin
  have hR := (norm_nonneg _).trans hx
  have cap : ∀ i, ‖X i-s‖ ≤ R := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [step]
      exact (distance_one hf hμ hL hh hh2 gs _).trans ih
  change ‖g (X n)‖ ≤ _
  have osc : L*R*|h-1|^n ≤ L*R*curve n h (μ/L) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hL.le hR)
  have easy : ‖g (X n)‖ ≤ L*R :=
    (initial hf hμ hL gs _).trans (mul_le_mul_of_nonneg_left (cap n) hL.le)
  by_cases base : n = 0 ∨ h = 0 ∨ h = 2
  · apply easy.trans
    apply le_trans _ osc
    rcases base with e|e|e <;> norm_num [e]
  have hn : 0 < n := Nat.pos_of_ne_zero (fun e => base (Or.inl e))
  have hpos : 0 < h := hh.lt_of_ne (fun e => base (Or.inr (Or.inl e.symm)))
  have hlt : h < 2 := hh2.lt_of_ne (fun e => base (Or.inr (Or.inr e)))
  rcases hμL.eq_or_lt with hEq|hStrict
  · subst μ
    have explicit : ∀ i, X i-s = (1-h)^i • (x-s) := by
      intro i
      induction i with
      | zero => simp [X,run]
      | succ i ih =>
        rw [step, equal_curv hf gs, smul_smul,div_mul_cancel₀ _ hL.ne',
          sub_right_comm,ih,pow_succ]
        module
    have e : ‖X n-s‖ = |h-1|^n*‖x-s‖ := by
      rw [explicit, norm_smul, Real.norm_eq_abs, abs_pow, abs_sub_comm]
    apply le_trans _ osc
    apply (initial hf hμ hL gs _).trans
    rw [e]
    calc L*(|h-1|^n*‖x-s‖) ≤ L*(|h-1|^n*R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity)) hL.le
      _ = L*R*|h-1|^n := by ring
  · let Y := fun i => X i-s
    have hp : 1-μ/L*h ≤ 1 := sub_le_self _ (by positivity)
    have hb : 0 < 1-μ/L*h+(h-1) := by
      have u : μ/L < 1 := (div_lt_one hL).mpr hStrict
      linarith [mul_lt_mul_of_pos_right u hpos]
    have hy : ∀ i, Y (i+1) = Y i-(h/L) • g (Y i+s) := by
      intro i
      unfold Y
      rw [step,sub_add_cancel,sub_right_comm]
    have u := unit_upper hn hp hb (by linarith) (rescale hf hL hpos s)
      (by simp) (by simp [gs]) Y hy
    have hy0 : Y 0 = x-s := rfl
    rw [show Y n + s = X n by simp [Y],norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hpos hL),hy0,show 1+(h-1)=h by ring] at u
    apply le_of_mul_le_mul_left _ (div_pos hpos hL)
    apply u.trans
    unfold curve
    calc _ ≤ rate (1-μ/L*h) (h-1) n*(h*R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hh) (rate_nonneg _ _ _)
      _ = _ := by field_simp

end THG
