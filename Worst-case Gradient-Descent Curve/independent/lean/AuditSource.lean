import AuditRate

/-!
Direct reading of Definition 1 with values in ℝ ∪ {+∞}. Convexity is
convexity of the epigraph. The subgradient test quantifies over the
whole space and uses addition in WithTop ℝ. This file imports no THG.
-/
noncomputable section
open scoped RealInnerProductSpace Gradient
namespace Referee.Source

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : E → WithTop ℝ} {x s u : E} {μ L h R : ℝ} {N : ℕ}

def epi (F : E → WithTop ℝ) : Set (E × ℝ) :=
  {z | F z.1 ≤ (z.2 : WithTop ℝ)}

def subgradient (F : E → WithTop ℝ) (x u : E) : Prop :=
  F x ≠ ⊤ ∧ ∀ y, F x + (↑⟪u,y-x⟫ : WithTop ℝ) ≤ F y

def Smooth (F : E → WithTop ℝ) (μ L : ℝ) : Prop :=
  (∃ x, F x ≠ ⊤) ∧ IsClosed (epi F) ∧ Convex ℝ (epi F) ∧
  (∀ x y u v, subgradient F x u → subgradient F y v →
    1/L * ‖u-v‖ ≤ ‖x-y‖) ∧
  Convex ℝ (epi (fun x => F x + (↑((-(μ/2 * ‖x‖^2)) : ℝ) : WithTop ℝ)))

/-- The denominator is interpreted by a limit only when needed.
At N = 0 even p = 0 has the ordinary zero exponent. -/
def rhs (μ L h R : ℝ) (N : ℕ) : ℝ :=
  let κ := μ/L
  L*R*max
    (if κ = 0 then 1/(N*h + 1) else
     if 1-κ*h = 0 ∧ 0 < N then 0 else κ/((κ-1)+(1-κ*h)^(-(N:ℤ))))
    (|1-h|^N)

/-- All admissible F must be finite and differentiable. No finite-domain or
differentiability hypothesis is needed to formulate this assertion. -/
def Claim : Prop :=
  ∀ (d N : ℕ) (μ L h R : ℝ), 0 ≤ μ → μ < L → 0 ≤ R → 0 ≤ h → h ≤ 2 →
  ∀ (F : Space d → WithTop ℝ) (s : Space d), Smooth F μ L → (∀ y, F s ≤ F y) →
  ∃ f : Space d → ℝ, (∀ x, F x = (f x : WithTop ℝ)) ∧ Differentiable ℝ f ∧
    ∀ X : ℕ → Space d, ‖X 0 - s‖ ≤ R →
      (∀ i < N, X (i+1) = X i - (h/L) • ∇ f (X i)) →
      ‖∇ f (X N)‖ ≤ rhs μ L h R N

def Outcomes (d N : ℕ) (μ L h R : ℝ) : Set ℝ :=
  {v | ∃ (F : Space d → WithTop ℝ) (s : Space d) (f : Space d → ℝ) (X : ℕ → Space d),
    Smooth F μ L ∧ (∀ y, F s ≤ F y) ∧ (∀ x, F x = (f x : WithTop ℝ)) ∧
    Differentiable ℝ f ∧ ‖X 0 - s‖ ≤ R ∧
    (∀ i < N, X (i+1) = X i - (h/L) • ∇ f (X i)) ∧ ‖∇ f (X N)‖ = v}

def Tight : Prop :=
  ∀ (d N : ℕ), 0 < d → ∀ (μ L h R : ℝ), 0 ≤ μ → μ < L → 0 ≤ R → 0 ≤ h → h ≤ 2 →
  IsGreatest (Outcomes d N μ L h R) (rhs μ L h R N)

def domain (F : E → WithTop ℝ) : Set E := {x | F x ≠ ⊤}
def value (F : E → WithTop ℝ) (x : E) := (F x).untopD 0

private theorem repr {a : WithTop ℝ} (ha : a ≠ ⊤) :
    (↑(a.untopD 0) : WithTop ℝ) = a := by
  induction a using WithTop.recTopCoe with
  | top => exact (ha rfl).elim
  | coe a => rw [WithTop.untopD_coe]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem real_value (hx : x ∈ domain F) : F x = (value F x : WithTop ℝ) :=
  (repr hx).symm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem epi_eq (F : E → WithTop ℝ) :
    epi F = {z : E × ℝ | z.1 ∈ domain F ∧ value F z.1 ≤ z.2} := by
  ext z
  change F z.1 ≤ (↑z.2 : WithTop ℝ) ↔ _
  by_cases hz : F z.1 = ⊤
  · simp [domain,hz]
  · have hx : z.1 ∈ domain F := hz
    rw [real_value hx,WithTop.coe_le_coe]
    exact (and_iff_right hx).symm

omit [InnerProductSpace ℝ E] in
private theorem shifted_epi (F : E → WithTop ℝ) (μ : ℝ) :
    epi (fun x => F x + (↑((-(μ/2 * ‖x‖^2)) : ℝ) : WithTop ℝ)) =
      {z : E × ℝ | z.1 ∈ domain F ∧ value F z.1 - μ/2 * ‖z.1‖^2 ≤ z.2} := by
  ext z
  change F z.1 + (↑((-(μ/2 * ‖z.1‖^2)) : ℝ) : WithTop ℝ) ≤ ↑z.2 ↔ _
  by_cases hz : F z.1 = ⊤
  · simp [domain,hz]
  · have hx : z.1 ∈ domain F := hz
    rw [real_value hx,← WithTop.coe_add,WithTop.coe_le_coe,← sub_eq_add_neg]
    exact (and_iff_right hx).symm

theorem subgradient_iff : subgradient F x u ↔ Support (domain F) (value F) x u := by
  constructor
  · rintro ⟨hx,sup⟩
    refine ⟨hx,fun y hy => ?_⟩
    have v := sup y
    rw [real_value (show x ∈ domain F from hx),real_value hy,
      ← WithTop.coe_add,WithTop.coe_le_coe] at v
    exact v
  · rintro ⟨hx,sup⟩
    refine ⟨hx,fun y => ?_⟩
    by_cases he : F y = ⊤
    · rw [he]
      exact le_top
    · have hy : y ∈ domain F := he
      rw [real_value hx,real_value hy,← WithTop.coe_add,WithTop.coe_le_coe]
      exact sup y hy

theorem class_iff : Smooth F μ L ↔ Class (domain F) (value F) μ L := by
  have hc := convexOn_iff_convex_epigraph (𝕜 := ℝ) (s := domain F) (f := value F)
  have hs := convexOn_iff_convex_epigraph (𝕜 := ℝ) (s := domain F)
    (f := fun x => value F x - μ/2 * ‖x‖^2)
  unfold Smooth Class
  rw [shifted_epi,epi_eq,hc,hs]
  simp only [subgradient_iff]
  rfl

theorem at_minimum (hf : Smooth F μ L) (hm : ∀ y, F s ≤ F y) :
    s ∈ domain F ∧ ∀ y ∈ domain F, value F s ≤ value F y := by
  obtain ⟨z,hz⟩ := hf.1
  have hs : s ∈ domain F := by
    intro he
    exact hz (top_unique (he ▸ hm z))
  refine ⟨hs,fun y hy => ?_⟩
  have h0 := hm y
  rw [real_value hs,real_value hy,WithTop.coe_le_coe] at h0
  exact h0

theorem finite [FiniteDimensional ℝ E] (hL : 0 < L) (hf : Smooth F μ L) (hm : ∀ y, F s ≤ F y) :
    (∀ x, F x = (value F x : WithTop ℝ)) ∧ Differentiable ℝ (value F) := by
  obtain ⟨hs,hmin⟩ := at_minimum hf hm
  obtain ⟨full,hd,_⟩ := (class_iff.mp hf).standard hL hs hmin
  exact ⟨fun x => real_value (by rw [full]; exact Set.mem_univ x),hd⟩

theorem lift_iff {f : E → ℝ} :
    Smooth (fun y => (↑(f y) : WithTop ℝ)) μ L ↔ Class Set.univ f μ L := by
  rw [class_iff]
  have hD : domain (fun y => (↑(f y) : WithTop ℝ)) = Set.univ := by
    ext x
    simp [domain]
  have hV : value (fun y => (↑(f y) : WithTop ℝ)) = f := by
    ext x
    simp [value]
  rw [hD,hV]

theorem same_outcomes {d : ℕ} (hμ : 0 ≤ μ) (hL : 0 < L) :
    Outcomes d N μ L h R = Values (Space d) μ L h R N := by
  rw [same_values hμ hL]
  ext v
  constructor
  · rintro ⟨F,s,f,X,hf,hm,he,hd,hx,steps,hv⟩
    have e : F = (fun y => (↑(f y) : WithTop ℝ)) := funext he
    rw [e] at hf hm
    have hmin y : f s ≤ f y := WithTop.coe_le_coe.mp (hm y)
    obtain ⟨_,_,hc,hl,_⟩ := (lift_iff.mp hf).standard hL (Set.mem_univ s) (fun y _ => hmin y)
    refine ⟨f,s,X 0,hd,hc,hl,hmin,hx,?_⟩
    rw [← unroll (G := fun i => ∇ f (X i)) (g := ∇ f) steps (fun _ _ => rfl) N le_rfl]
    exact hv
  · rintro ⟨f,s,x,hd,hc,hl,hm,hx,hv⟩
    let X := fun i => (fun y => y - (h/L) • ∇ f y)^[i] x
    exact ⟨fun y => ↑(f y),s,f,X,lift_iff.mpr (to_original hμ hL hd hc hl),
      fun y => WithTop.coe_le_coe.mpr (hm y),fun _ => rfl,hd,hx,
      fun i _ => Function.iterate_succ_apply' _ _ _,hv⟩

theorem rhs_eq (N : ℕ) (hL : 0 < L) (hμ : 0 ≤ μ) (hμL : μ ≤ L)
    (hh : 0 ≤ h) (hh2 : h ≤ 2) (R : ℝ) : rhs μ L h R N = polynomial μ L h R N := by
  rcases Nat.eq_zero_or_pos N with rfl|hn
  · let κ := μ/L
    have hz : (if κ = 0 then (1:ℝ)/((0:ℕ)*h+1) else
        if 1-κ*h = 0 ∧ 0 < (0:ℕ) then 0 else κ/((κ-1)+(1-κ*h)^(-((0:ℕ):ℤ)))) = 1 := by
      by_cases hk : κ = 0
      · simp [hk]
      · simp [hk,div_self]
    unfold rhs polynomial
    dsimp only
    rw [hz]
    simp
  · rw [polynomial_matches hn hL hμ hμL hh hh2]
    simp [rhs,answer,hn]

end Referee.Source
