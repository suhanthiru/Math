import THG.Lift

/-! The literal fraction of THG §4.1.3, with its two singular cases
made explicit. The polynomial expression is also valid at n=0. -/
noncomputable section
set_option maxHeartbeats 2400000
namespace THG

theorem prog_fraction {κ h : ℝ} (hk : κ ≠ 0) (hp : 1-κ*h ≠ 0) (n : ℕ) :
    prog (1-κ*h) (h-1) n = κ/(κ-1+((1-κ*h)⁻¹)^n) := by
  let p := 1-κ*h
  have hp' : p^n ≠ 0 := pow_ne_zero n hp
  have eq : (κ-1+(p⁻¹)^n)*p^n = κ*(p^n+h*geo p n) := by
    rw [add_mul,inv_pow,inv_mul_cancel₀ hp']
    have geom : κ*h*geo p n = 1-p^n := by
      rw [show κ*h = 1-p by unfold p; ring,geo_id]
    linarith only [geom]
  unfold prog
  rw [show 1+(h-1)=h by ring]
  change p^n/(p^n+h*geo p n) = κ/(κ-1+(p⁻¹)^n)
  rw [← mul_div_mul_left (p^n) (p^n+h*geo p n) hk,
    ← mul_div_mul_right κ (κ-1+(p⁻¹)^n) hp',eq]

theorem prog_convex (h : ℝ) (n : ℕ) :
    prog (1-0*h) (h-1) n = 1/(1+(n:ℝ)*h) := by
  have ge : geo 1 n = (n : ℝ) := by
    induction n with
    | zero => simp [geo]
    | succ i ih => simp [geo,ih]
  rw [prog,zero_mul,sub_zero,one_pow,ge,show 1+(h-1)=h by ring,mul_comm h]

theorem prog_singular {κ h : ℝ} (hp : 1-κ*h = 0) {n : ℕ} (hn : 0 < n) :
    prog (1-κ*h) (h-1) n = 0 := by
  rw [prog,hp,zero_pow hn.ne',zero_div]

/-- Conjecture 3 in the notation of the author manuscript. The two
special values of the fraction are taken before forming the maximum. -/
theorem conjecture_three (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [Nontrivial F] {μ L h R : ℝ} (hμ : 0 ≤ μ)
    (hμL : μ ≤ L) (hL : 0 < L) (hh : 0 ≤ h) (hh2 : h ≤ 2) (hR : 0 ≤ R)
    {n : ℕ} (hn : 0 < n) :
    let κ := μ/L
    let P := if κ = 0 then 1/(1+(n:ℝ)*h) else
      if 1-κ*h = 0 then 0 else κ/(κ-1+((1-κ*h)⁻¹)^n)
    IsGreatest {v : ℝ | ∃ (f : F → ℝ) (g : F → F) (s x : F),
      SmoothSC μ L f g ∧ (∀ y, f s ≤ f y) ∧ ‖x-s‖ ≤ R ∧
      ‖g (run (h/L) g x n)‖ = v} (L*R*max P (|1-h|^n)) := by
  have eq := sharp_space F hμ hμL hL hh hh2 hR n
  unfold curve rate at eq
  dsimp only
  rw [abs_sub_comm]
  by_cases hk : μ/L = 0
  · rw [if_pos hk]
    rw [hk,prog_convex] at eq
    exact eq
  rw [if_neg hk]
  by_cases hp : 1-μ/L*h = 0
  · rw [if_pos hp]
    rw [prog_singular hp hn] at eq
    exact eq
  rw [if_neg hp]
  rw [prog_fraction hk hp] at eq
  exact eq

end THG
