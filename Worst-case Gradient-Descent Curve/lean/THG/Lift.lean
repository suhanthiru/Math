import THG.Gradient

/-! Orthogonal extension of one-dimensional examples in any nonzero real Hilbert space. -/
noncomputable section
set_option maxHeartbeats 2900000
open scoped RealInnerProductSpace
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def liftF (L : ℝ) (e : E) (f : ℝ → ℝ) (x : E) :=
  L*(‖x‖^2-⟪e,x⟫^2)/2 + f ⟪e,x⟫

def liftG (L : ℝ) (e : E) (g : ℝ → ℝ) (x : E) :=
  L • x + (g ⟪e,x⟫-L*⟪e,x⟫) • e

theorem residual_pos {e : E} (he : ‖e‖ = 1) (x : E) :
    0 ≤ ‖x‖^2-⟪e,x⟫^2 := by
  have h : |⟪e,x⟫| ≤ ‖x‖ := by simpa only [he,one_mul] using abs_real_inner_le_norm e x
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  exact sub_nonneg.mpr h2

theorem lift_curv {μ L : ℝ} {f g : ℝ → ℝ} (hf : Curv μ L f g)
    (hm : μ ≤ L) {e : E} (he : ‖e‖ = 1) :
    Curv μ L (liftF L e f) (liftG L e g) := by
  intro x y
  have identity :
      2*(liftF L e f x-liftF L e f y-⟪liftG L e g y,x-y⟫) =
      L*(‖x-y‖^2-⟪e,x-y⟫^2)+
      2*(f ⟪e,x⟫-f ⟪e,y⟫-⟪g ⟪e,y⟫,⟪e,x⟫-⟪e,y⟫⟫) := by
    rw [rin]
    unfold liftF liftG
    ip_norm
    ring
  rw [identity,← inner_sub_right e x y]
  obtain ⟨lo,hi⟩ := hf ⟪e,x⟫ ⟪e,y⟫
  rw [Real.norm_eq_abs,sq_abs,← inner_sub_right] at lo hi
  constructor
  · linarith only [lo,mul_nonneg (sub_nonneg.mpr hm) (residual_pos he (x-y))]
  · linarith only [hi]

theorem lift_min {L : ℝ} {f : ℝ → ℝ} (hL : 0 < L) (hf : ∀ y, f 0 ≤ f y)
    {e : E} (he : ‖e‖ = 1) (x : E) : liftF L e f 0 ≤ liftF L e f x := by
  simp only [liftF,norm_zero,inner_zero_right]
  linarith only [hf ⟪e,x⟫, mul_nonneg hL.le (residual_pos he x)]

theorem lift_grad (L : ℝ) (g : ℝ → ℝ) {e v : E} (he : ‖e‖ = 1)
    (hv : ⟪e,v⟫ = 0) (a b : ℝ) :
    liftG L e g (a • e + b • v) = g a • e + (L*b) • v := by
  have h0 : ⟪e,a • e + b • v⟫ = a := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,he,hv]
    ring
  rw [liftG,h0]
  module

theorem lift_run {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) {e v : E}
    (he : ‖e‖ = 1) (hv : ⟪e,v⟫ = 0) (R h : ℝ) (n : ℕ) :
    run (h/L) (liftG L e g) (R • e + v) n =
    run (h/L) g R n • e + (1-h)^n • v := by
  induction n with
  | zero => simp [run]
  | succ i ih =>
    rw [run,ih,lift_grad L g he hv,run,pow_succ,smul_eq_mul]
    have hdiv : h/L*L = h := div_mul_cancel₀ _ hL.ne'
    rw [smul_add,smul_smul,smul_smul,← mul_assoc,hdiv]
    module

theorem lift_norm {e v : E} (he : ‖e‖ = 1) (hv : ⟪e,v⟫ = 0) (a b : ℝ) :
    ‖a • e + b • v‖^2 = a^2+b^2*‖v‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hv,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,he,mul_one,mul_pow,sq_abs,sq_abs]
  ring

variable [CompleteSpace E]

/-- Extend an attaining line example by a quadratic orthogonal complement. -/
theorem orthogonal_example {μ L h R : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hL : 0 < L)
    (hh : 0 ≤ h) (hh2 : h ≤ 2) (hR : 0 ≤ R) (n : ℕ)
    {e v : E} (he : ‖e‖ = 1) (hv : ⟪e,v⟫ = 0)
    (active : v = 0 ∨ curve n h (μ/L) = |h-1|^n) :
    ∃ f g, SmoothSC μ L f g ∧ (∀ y, f 0 ≤ f y) ∧
      ‖g (run (h/L) g (R • e + v) n)‖ = L*‖R • e + v‖*curve n h (μ/L) := by
  obtain ⟨f,g,hf,hm,_,endval⟩ := attained hμ hμL hL hh hh2 hR n
  refine ⟨liftF L e f,liftG L e g,(lift_curv hf hμL he).smooth hμ hL,lift_min hL hm he,?_⟩
  have v0 : 0 ≤ curve n h (μ/L) := rate_nonneg (1-μ/L*h) (h-1) n
  rw [lift_run hL g he hv,lift_grad L g he hv]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hL.le (norm_nonneg _)) v0)).mp
  have ps : ‖R • e + v‖^2 = R^2+‖v‖^2 := by simpa using lift_norm he hv R 1
  have fe : (g (run (h/L) g R n))^2 = (L*R*curve n h (μ/L))^2 := by
    rw [← endval,Real.norm_eq_abs,sq_abs]
  rw [lift_norm he hv,fe,mul_pow (L*‖R • e + v‖),mul_pow L ‖R • e + v‖,ps]
  rcases active with hz|hs
  · rw [hz,norm_zero]
    ring
  · rw [hs,abs_sub_comm,← abs_pow,mul_pow (L*R),sq_abs]
    ring

theorem gradient_attained_space [Nontrivial E] {μ L h R : ℝ} (hμ : 0 ≤ μ)
    (hμL : μ ≤ L) (hL : 0 < L) (hh : 0 ≤ h) (hh2 : h ≤ 2) (hR : 0 ≤ R) (n : ℕ) :
    ∃ (f : E → ℝ) (g : E → E) (x : E), SmoothSC μ L f g ∧
      (∀ y, f 0 ≤ f y) ∧ ‖x-0‖ = R ∧
      ‖g (run (h/L) g x n)‖ = L*R*curve n h (μ/L) := by
  obtain ⟨z,hz⟩ := exists_ne (0:E)
  let e := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := by
    rw [show e = ‖z‖⁻¹ • z by rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  obtain ⟨f,g,hf,hm,fin⟩ := orthogonal_example hμ hμL hL hh hh2 hR n he
    (inner_zero_right e) (Or.inl rfl)
  have hd : ‖R • e + 0‖ = R := by rw [add_zero,norm_smul,he,Real.norm_eq_abs,abs_of_nonneg hR,mul_one]
  rw [hd] at fin
  exact ⟨f,g,R • e + 0,hf,hm,by rw [sub_zero,hd],fin⟩

/-- The Huber and quadratic components can coexist in arbitrary proportions
at balance. Every position, including the terminal one, is specified. -/
theorem balanced_example {μ L h R : ℝ} {n : ℕ} (hμ : 0 ≤ μ) (hμL : μ ≤ L)
    (hL : 0 < L) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (bal : Balanced (1-μ/L*h) (h-1) n)
    {e v : E} (he : ‖e‖ = 1) (hv : ⟪e,v⟫ = 0) :
    let d := a (1-μ/L*h) (h-1)
    let τ := R/d n
    let x := R • e + v
    let f := liftF L e (huber μ L τ)
    let g := liftG L e (dhuber μ L τ)
    SmoothSC μ L f g ∧ (∀ y, f 0 ≤ f y) ∧
      (∀ i ≤ n, run (h/L) g x i = (τ*d (n-i)) • e + (1-h)^i • v) ∧
      ‖g (run (h/L) g x n)‖ = L*‖x‖*curve n h (μ/L) := by
  let d := a (1-μ/L*h) (h-1)
  let τ := R/d n
  obtain ⟨ht,path⟩ := huber_path hL hR hh bal.p0 n
  change 0 ≤ τ at ht
  change ∀ i ≤ n, run (h/L) (dhuber μ L τ) R i = τ*d (n-i) at path
  refine ⟨(lift_curv (huber_curv hμL ht) hμL he).smooth hμ hL,
    lift_min hL (huber_min hμ hμL ht) he,?_,?_⟩
  · intro i hi
    exact (lift_run hL (dhuber μ L τ) he hv R h i).trans
      (by rw [path i hi])
  have cross : prog (1-μ/L*h) (h-1) n = |h-1|^n := by
    rw [prog_eq bal.p0,bal.eqn,t,inv_pow,inv_inv,abs_of_pos bal.r0]
  have radius : τ = R*|h-1|^n := by rw [← cross,prog_eq bal.p0]; exact div_eq_mul_inv _ _
  have last : run (h/L) (dhuber μ L τ) R n = τ := by
    rw [path n le_rfl,Nat.sub_self]
    simp [d]
  have ps : ‖R • e + v‖^2 = R^2+‖v‖^2 := by simpa using lift_norm he hv R 1
  change ‖liftG L e (dhuber μ L τ) (run (h/L) (liftG L e (dhuber μ L τ)) (R • e + v) n)‖ = L*‖R • e + v‖*curve n h (μ/L)
  rw [lift_run hL (dhuber μ L τ) he hv,lift_grad L (dhuber μ L τ) he hv,last,
    huber_outer ht le_rfl,show μ*τ+(L-μ)*τ = L*τ by ring,curve,rate,cross,max_self]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [lift_norm he hv,mul_pow (L*‖R • e + v‖),mul_pow L ‖R • e + v‖,ps,radius,
    abs_sub_comm,← abs_pow]
  simp only [mul_pow,sq_abs]
  ring

/-- The exact maximum in any specified nonzero real Hilbert space. -/
theorem sharp_space (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [Nontrivial F] {μ L h R : ℝ} (hμ : 0 ≤ μ)
    (hμL : μ ≤ L) (hL : 0 < L) (hh : 0 ≤ h) (hh2 : h ≤ 2) (hR : 0 ≤ R) (n : ℕ) :
    IsGreatest {v : ℝ | ∃ (f : F → ℝ) (g : F → F) (s x : F),
      SmoothSC μ L f g ∧ (∀ y, f s ≤ f y) ∧ ‖x-s‖ ≤ R ∧
      ‖g (run (h/L) g x n)‖ = v} (L*R*curve n h (μ/L)) := by
  constructor
  · obtain ⟨f,g,x,hf,hm,hd,he⟩ := gradient_attained_space (E := F) hμ hμL hL hh hh2 hR n
    exact ⟨f,g,0,x,hf,hm,hd.le,he⟩
  · rintro v ⟨f,g,s,x,hf,hm,hd,rfl⟩
    exact gradient_upper hf hμ hμL hL hh hh2 hm hd n

end THG
