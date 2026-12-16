import AuditEquiv

/-!
A second expression for the factor, including N=0 and equal curvature.
The denominator is proved to be at least one. No part of THG is imported.
-/
noncomputable section
open scoped RealInnerProductSpace Gradient
namespace Referee

def polynomial (μ L h R : ℝ) (N : ℕ) : ℝ :=
  let p := 1-(μ/L)*h
  L*R*max (p^N/(p^N+h*∑ i ∈ Finset.range N, p^i)) (|1-h|^N)

def AllCases : Prop :=
  ∀ (d N : ℕ) (_ : 0 < d) (μ L h R : ℝ),
  0 < L → 0 ≤ μ → μ ≤ L → 0 ≤ h → h ≤ 2 → 0 ≤ R →
    IsGreatest (Values (Space d) μ L h R N) (polynomial μ L h R N)

private theorem geom (p : ℝ) (N : ℕ) :
    (1-p)*(∑ i ∈ Finset.range N, p^i) = 1-p^N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

private theorem factor (κ h : ℝ) (N : ℕ) :
    let p := 1-κ*h
    κ*(p^N+h*∑ i ∈ Finset.range N, p^i) = 1-(1-κ)*p^N := by
  dsimp only
  linarith only [geom (1-κ*h) N]

theorem regular_denominator {κ h : ℝ} (N : ℕ) (hk : 0 ≤ κ) (hk' : κ ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 2) :
    let p := 1-κ*h
    1 ≤ p^N+h*∑ i ∈ Finset.range N, p^i := by
  by_cases hz : κ = 0
  · subst κ
    simp only [zero_mul,sub_zero,one_pow]
    exact le_add_of_nonneg_right (by positivity)
  let p := 1-κ*h
  have hp : |p| ≤ 1 := by
    unfold p
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hn : p^N ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hp
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hk (Ne.symm hz))
  have F := factor κ h N
  change κ * 1 ≤ κ * (p^N+h*∑ i ∈ Finset.range N, p^i)
  change κ * (p^N+h*∑ i ∈ Finset.range N, p^i) = 1-(1-κ)*p^N at F
  rw [F]
  linarith only [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hn)]

theorem polynomial_matches {μ L h R : ℝ} {N : ℕ} (hn : 0 < N)
    (hL : 0 < L) (hm : 0 ≤ μ) (hmL : μ ≤ L) (hh : 0 ≤ h) (hh' : h ≤ 2) :
    polynomial μ L h R N = answer μ L h R N := by
  let k := μ/L
  let p := 1-k*h
  let d := p^N+h*∑ i ∈ Finset.range N, p^i
  have hk : 0 ≤ k := div_nonneg hm hL.le
  have hk' : k ≤ 1 := (div_le_one hL).mpr hmL
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (regular_denominator N hk hk' hh hh')
  have eq : p^N/d =
      (if k = 0 then 1/(N*h+1) else if p = 0 then 0 else k/((k-1)+p^(-(N:ℤ)))) := by
    by_cases hz : k = 0
    · have hp : p = 1 := by simp [p,hz]
      rw [if_pos hz]
      unfold d
      simp [hp,mul_comm h,add_comm (N*h)]
    rw [if_neg hz]
    by_cases hp : p = 0
    · rw [if_pos hp,hp,zero_pow hn.ne',zero_div]
    rw [if_neg hp]
    have ne : k-1+p^(-(N:ℤ)) ≠ 0 :=
      denominator N (lt_of_le_of_ne hk (Ne.symm hz)) hk' hh hh' hp
    rw [div_eq_div_iff hd.ne' ne]
    have F : k*d = 1-(1-k)*p^N := factor k h N
    rw [F,mul_add,zpow_neg,zpow_natCast,mul_inv_cancel₀ (pow_ne_zero N hp)]
    ring
  exact congrArg (fun z => L*R*max z (|1-h|^N)) eq

theorem zero_iterations {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 < L) (h R : ℝ) :
    Values E μ L h R 0 = Values E μ L 0 R 1 := by
  rw [same_values hμ hL,same_values hμ hL]
  simp only [Function.iterate_zero_apply,Function.iterate_one,zero_div,zero_smul,sub_zero]

theorem zero_rate (μ L h R : ℝ) :
    polynomial μ L h R 0 = polynomial μ L 0 R 1 := by simp [polynomial]

end Referee
