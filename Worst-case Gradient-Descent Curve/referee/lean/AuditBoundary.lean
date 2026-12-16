import THG.Moreau

/-! Stress test for the range of Corollary 7. The one-step gap for large
steps has a different exact value. This is a test outside the joint region,
not a violation of the final-gradient theorem. Penalties incorporate λ. -/
noncomputable section
open THG
open scoped RealInnerProductSpace
set_option maxHeartbeats 3800000
namespace Referee.Boundary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {ψ : E → ℝ} {P : E → E} {s : E} {β r R : ℝ}

omit [InnerProductSpace ℝ E] in
theorem stat (hp : Prox D ψ P) (hs : s ∈ D) (hm : ∀ y ∈ D, ψ s ≤ ψ y) :
    P s = s := by
  have h := (hp s).2 s hs
  rw [sub_self,norm_zero] at h
  have e : ‖P s-s‖^2 = 0 := le_antisymm
    (by linarith only [h,hm _ (hp s).1]) (sq_nonneg _)
  exact sub_eq_zero.mp (by simpa using e : P s - s = 0)

theorem angle (hb : 0 ≤ β) (hc : StrongOn β D ψ) (hp : Prox D ψ P)
    (hs : s ∈ D) (hm : ∀ y ∈ D, ψ s ≤ ψ y) (x : E) :
    (1+β)*‖P x-s‖^2 ≤ ⟪x-s,P x-s⟫ := by
  have h := prox_model hb hc hp x hs
  have k := prox_model hb hc hp s (hp x).1
  rw [stat hp hs hm] at k
  have e : ⟪x-P x,s-P x⟫ = ‖P x-s‖^2-⟪x-s,P x-s⟫ := by
    ip_norm
    ring
  rw [e,norm_sub_rev s (P x)] at h
  rw [sub_self,inner_zero_left] at k
  linarith only [h,k]

theorem cap (hb : 0 ≤ β) (hc : StrongOn β D ψ) (hp : Prox D ψ P)
    (hs : s ∈ D) (x : E) :
    2*(2+β)*(ψ (P x)-ψ s) ≤ ‖x-s‖^2 := by
  have h := prox_model hb hc hp x hs
  have e :
      ‖x-s‖^2 + (2+β)*(2*⟪x-P x,s-P x⟫ + β*‖s-P x‖^2) =
      ‖x-s-(2+β) • (P x-s)‖^2 := by
    ip_norm
    ring
  linarith only [e,sq_nonneg ‖x-s-(2+β) • (P x-s)‖,
    mul_le_mul_of_nonneg_left h (show 0 ≤ 2+β by linarith)]

/-- The cutoff is h = 1+r ≥ 2/(1+κ) with κ = β/(1+β). -/
theorem upper_large (hb : 0 ≤ β) (hc : StrongOn β D ψ) (hp : Prox D ψ P)
    (hs : s ∈ D) (hm : ∀ y ∈ D, ψ s ≤ ψ y) {x : E} (hx : ‖x-s‖ ≤ R)
    (hr : 0 ≤ r) (gate : 1 ≤ r*(1+2*β)) :
    ψ (P (x-(1+r) • (x-P x)))-ψ s ≤ r^2*R^2/(2*(2+β)) := by
  let y := x-(1+r) • (x-P x)
  have e : ‖y-s‖^2 = r^2*‖x-s‖^2+(1+r)^2*‖P x-s‖^2-
      2*r*(1+r)*⟪x-s,P x-s⟫ := by
    unfold y
    ip_norm
    ring
  have b : ‖y-s‖^2 ≤ r^2*‖x-s‖^2 := by
    linarith only [e,mul_le_mul_of_nonneg_left (angle hb hc hp hs hm x)
      (show 0 ≤ 2*r*(1+r) by positivity),mul_nonneg
        (mul_nonneg (show 0 ≤ 1+r by positivity) (sub_nonneg.mpr gate)) (sq_nonneg ‖P x-s‖)]
  have u := (cap hb hc hp hs y).trans (b.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg r)))
  apply (le_div_iff₀ (by positivity : 0 < 2*(2+β))).mpr
  rw [mul_comm]
  exact u

/-- Penalty restricted to the nonpositive ray. -/
def cost (β τ u : ℝ) := β/2*u^2-τ*u
def prox (β τ x : ℝ) := min 0 ((x+τ)/(1+β))

theorem ray_closed (β τ : ℝ) :
    IsClosed {z : ℝ × ℝ | z.1 ∈ Set.Iic (0:ℝ) ∧ cost β τ z.1 ≤ z.2} := by
  exact (isClosed_Iic.preimage continuous_fst).inter
    (isClosed_le (by unfold cost; fun_prop) continuous_snd)

theorem ray_strong (β τ : ℝ) : StrongOn β (Set.Iic 0) (cost β τ) := by
  intro x hx y hy a ha ha'
  simp only [Set.mem_Iic, cost, smul_eq_mul,Real.norm_eq_abs,sq_abs] at *
  constructor
  · linarith only [mul_nonpos_of_nonneg_of_nonpos ha hy,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha') hx]
  · exact le_of_eq (by ring)

theorem ray_min (hb : 0 ≤ β) {τ : ℝ} (ht : 0 ≤ τ) :
    ∀ y ∈ Set.Iic (0:ℝ), cost β τ 0 ≤ cost β τ y := by
  intro y hy
  simp only [cost]
  linarith only [mul_nonneg hb (sq_nonneg y), mul_nonpos_of_nonneg_of_nonpos ht
    (show y ≤ 0 from hy)]

theorem ray_prox (hb : 0 ≤ β) (τ : ℝ) :
    Prox (Set.Iic 0) (cost β τ) (prox β τ) := by
  intro x
  have pos : 0 < 1+β := by linarith
  let z := prox β τ x
  refine ⟨show min 0 ((x+τ)/(1+β)) ≤ 0 from min_le_left _ _,?_⟩
  intro u hu
  have k : 0 ≤ ((1+β)*z-(x+τ))*(u-z) := by
    unfold z prox
    by_cases hz : 0 ≤ (x+τ)/(1+β)
    · rw [min_eq_left hz,mul_zero,zero_sub,sub_zero]
      have ha := (le_div_iff₀ pos).mp hz
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hu
    rw [min_eq_right (le_of_not_ge hz),mul_div_cancel₀ _ pos.ne',sub_self,zero_mul]
  change 2*cost β τ z + ‖z-x‖^2 ≤ _
  simp only [cost,Real.norm_eq_abs,sq_abs]
  linarith only [k,mul_nonneg pos.le (sq_nonneg (u-z))]

theorem attained_large (hb : 0 ≤ β) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    let τ := r*R/(2+β)
    let P := prox β τ
    let F := cost β τ
    StrongOn β (Set.Iic 0) F ∧ Prox (Set.Iic 0) F P ∧
    IsClosed {z : ℝ × ℝ | z.1 ∈ Set.Iic (0:ℝ) ∧ F z.1 ≤ z.2} ∧
    (∀ y ∈ Set.Iic (0:ℝ), F 0 ≤ F y) ∧ ‖R-0‖ ≤ R ∧
    F (P (R-(1+r) • (R-P R))) - F 0 = r^2*R^2/(2*(2+β)) := by
  intro τ P F
  have ht : 0 ≤ τ := by unfold τ; positivity
  refine ⟨ray_strong _ _,ray_prox hb _,ray_closed _ _,ray_min hb ht,
    by simp [Real.norm_eq_abs,abs_of_nonneg hR],?_⟩
  have pr : P R = 0 := min_eq_left (by positivity : 0 ≤ (R+τ)/(1+β))
  have neg : P (-(r*R)) = -τ := by
    have v : (-(r*R)+τ)/(1+β) = -τ := by
      unfold τ
      field_simp
      ring
    unfold P prox
    rw [v,min_eq_right (neg_nonpos.mpr ht)]
  rw [pr,smul_eq_mul,show R-(1+r)*(R-0) = -(r*R) by ring,neg]
  unfold F cost τ
  field_simp
  ring

theorem specific :
    let β : ℝ := 1/3
    let h : ℝ := 8/5
    let p := 1-(β/(1+β))*h
    let A := 1+h/p
    let B := 1/(h-1)
    1 ≤ (h-1)*(1+2*β) ∧
    (h-1)^2/(2*(2+β)) = 27/350 ∧
    1/(2*A*(2+β*A)) < 27/350 ∧ 27/350 < 1/(2*B*(2+β*B)) := by
  norm_num

#print axioms Referee.Boundary.upper_large
#print axioms Referee.Boundary.attained_large
#print axioms Referee.Boundary.specific
end Referee.Boundary
