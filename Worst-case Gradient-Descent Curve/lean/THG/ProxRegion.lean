import THG.Prox

/-! Sharp terminal objective for proximal minimization up to the switch. -/
noncomputable section
set_option maxHeartbeats 3400000
namespace THG

theorem prox_realize_region {β h R q Δ : ℝ} {n : ℕ} (hb : 0 ≤ β) (hh : 0 ≤ h)
    (hp : 0 < 1-β/(1+β)*h)
    (member : Region (a (1-β/(1+β)*h) (h-1) n) β R q (Δ+q^2/2)) :
    ∃ (ψ P : ℝ → ℝ) (x : ℝ), StrongOn β Set.univ ψ ∧ Prox Set.univ ψ P ∧
      (∀ y ∈ Set.univ, ψ 0 ≤ ψ y) ∧ ‖x-0‖ ≤ R ∧
      ‖residual P (run h (residual P) x n)‖ = q ∧
      ψ (P (run h (residual P) x n)) - ψ 0 = Δ := by
  have den : 0 < 1+β := by linarith
  have hk := div_nonneg hb den.le
  have hk1 : β/(1+β) < 1 := (div_lt_one den).mpr (by linarith)
  have t : β/(1+β)/(1-β/(1+β)) = β := by
    rw [show 1-β/(1+β) = 1/(1+β) by field_simp; ring]
    field_simp
  have mem : Region (a (1-β/(1+β)*h) (h-1) n) (β/(1+β)/(1-β/(1+β))) R q
      (Δ+q^2/2) := by rw [t]; exact member
  obtain ⟨τ,x,ht,_,_,dist,gn,val⟩ := realize_region hk hk1 hh hp mem
  let ψ := penalty β τ
  let P := soft β τ
  let y := run h (residual P) x n
  have resolv : residual P = dhuber (β/(1+β)) 1 τ := soft_residual hb
  have endg : ‖residual P y‖ = q := by
    unfold y
    rw [resolv]
    exact gn
  have endf : envF ψ P y-envF ψ P 0 = Δ+q^2/2 := by
    unfold y
    rw [resolv]
    unfold ψ P
    rw [penalty_envelope hb ht,penalty_envelope hb ht]
    exact val
  have hm := (envelope_min (soft_prox hb ht) (Set.mem_univ 0) (penalty_min hb ht)).2
  change envF ψ P 0 = ψ 0 at hm
  rw [hm,envF,norm_sub_rev,show ‖y-P y‖ = q from endg] at endf
  refine ⟨ψ,P,x,penalty_strong ht,soft_prox hb ht,penalty_min hb ht,dist,endg,?_⟩
  change ψ (P y) - ψ 0 = Δ
  linarith only [endf]

theorem Region.gap {A β R q Δ : ℝ} (ha : 0 < A) (hb : 0 ≤ β)
    (h : Region A β R q (Δ+q^2/2)) : Δ ≤ R^2/(2*A*(2+β*A)) := by
  obtain ⟨_,z,hz,cap,_,he⟩ := h
  have pos : 0 < 2+β*A := by positivity
  have tmp : 2*A*Δ ≤ 2*R*z-(2+β*A)*z^2 := by
    linarith only [mul_le_mul_of_nonneg_right cap hz,congrArg (fun v => A*v) he]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right tmp pos.le,sq_nonneg (R-(2+β*A)*z)]

theorem Region.gap_possible {A β R : ℝ} (ha : 0 < A) (hb : 0 ≤ β) (hR : 0 ≤ R) :
    ∃ q : ℝ, Region A β R q (R^2/(2*A*(2+β*A))+q^2/2) := by
  let z := R/(2+β*A)
  let q := z/A+β*z
  have hz : 0 ≤ z := by unfold z; positivity
  have pos : 0 < 2+β*A := by positivity
  refine ⟨q,by unfold q; positivity,z,hz,?_,?_,?_⟩
  · apply le_of_eq
    unfold q z
    field_simp
    ring
  · unfold q
    exact le_add_of_nonneg_left (by positivity)
  · unfold q z
    field_simp
    ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem Apos {β h : ℝ} (hh : 0 ≤ h) (hp : 0 < 1-β/(1+β)*h) (n : ℕ) :
    0 < a (1-β/(1+β)*h) (h-1) n := by
  unfold a
  rw [show 1+(h-1)=h by ring]
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hh (S_nonneg hp _))

theorem prox_gap_bound {β h R : ℝ} {C : Set E} {ψ : E → ℝ} {P : E → E}
    {n : ℕ} (hb : 0 ≤ β) (hc : StrongOn β C ψ) (hp : Prox C ψ P)
    (hh : 0 < h) (hn : 0 < n) (hp0 : 0 < 1-β/(1+β)*h)
    (act : |h-1|^n ≤ prog (1-β/(1+β)*h) (h-1) n)
    {s x : E} (hs : s ∈ C) (hm : ∀ y ∈ C, ψ s ≤ ψ y) (hx : ‖x-s‖ ≤ R) :
    let A := a (1-β/(1+β)*h) (h-1) n
    ψ (P (run h (residual P) x n)) - ψ s ≤ R^2/(2*A*(2+β*A)) := by
  have mem := prox_region hb hc hp hh hn hp0 act hs hm hx
  dsimp only at mem ⊢
  exact Region.gap (Apos hh.le hp0 n) hb mem

theorem prox_gap_attained {β h R : ℝ} {n : ℕ} (hb : 0 ≤ β) (hh : 0 ≤ h)
    (hp0 : 0 < 1-β/(1+β)*h) (hR : 0 ≤ R) :
    let A := a (1-β/(1+β)*h) (h-1) n
    ∃ (ψ P : ℝ → ℝ) (x : ℝ), StrongOn β Set.univ ψ ∧ Prox Set.univ ψ P ∧
      (∀ y ∈ Set.univ, ψ 0 ≤ ψ y) ∧ ‖x-0‖ ≤ R ∧
      ψ (P (run h (residual P) x n)) - ψ 0 = R^2/(2*A*(2+β*A)) := by
  obtain ⟨_,hmem⟩ := Region.gap_possible (Apos hh hp0 n) hb hR
  obtain ⟨ψ,P,x,hc,hp,hm,dist,_,val⟩ := prox_realize_region hb hh hp0 hmem
  exact ⟨ψ,P,x,hc,hp,hm,dist,val⟩

end THG
