import THG.Region

/-! Moreau envelopes in the units psi = lambda times the original objective.
A domain and actual proximal minimizers are supplied. No subgradient oracle
or finite interpolation theorem is assumed. -/
noncomputable section
set_option maxHeartbeats 3000000
open scoped RealInnerProductSpace
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def StrongOn (β : ℝ) (C : Set E) (ψ : E → ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    x + t • (y-x) ∈ C ∧
    2*ψ (x + t • (y-x)) ≤ (1-t)*(2*ψ x) + t*(2*ψ y)-β*t*(1-t)*‖y-x‖^2

def Prox (C : Set E) (ψ : E → ℝ) (P : E → E) : Prop :=
  ∀ y, P y ∈ C ∧ ∀ u ∈ C, 2*ψ (P y) + ‖P y-y‖^2 ≤ 2*ψ u + ‖u-y‖^2

def envF (ψ : E → ℝ) (P : E → E) (x : E) := ψ (P x) + ‖P x-x‖^2/2
def residual (P : E → E) (x : E) := x-P x

private theorem small_multiple {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ t*b) : a ≤ 0 := by
  by_contra! pos
  have den : 0 < 2*(1+b) := by linarith
  let t := min 1 (a/(2*(1+b)))
  have ht : 0 < t := lt_min zero_lt_one (div_pos pos den)
  have small := (le_div_iff₀ den).mp (show t ≤ _ from min_le_right _ _)
  linarith only [pos,ht,small,h t ht (min_le_left _ _)]

theorem prox_model {β : ℝ} {C : Set E} {ψ : E → ℝ} {P : E → E}
    (hb : 0 ≤ β) (hc : StrongOn β C ψ) (hp : Prox C ψ P)
    (y : E) {u : E} (hu : u ∈ C) :
    2*⟪y-P y,u-P y⟫ + β*‖u-P y‖^2 ≤ 2*(ψ u-ψ (P y)) := by
  apply sub_nonpos.mp
  apply small_multiple (mul_nonneg (show 0 ≤ 1+β by linarith) (sq_nonneg ‖u-P y‖))
  intro t ht ht1
  obtain ⟨hz,model⟩ := hc (P y) (hp y).1 u hu t ht.le ht1
  have minv := (hp y).2 _ hz
  have diff :
      ‖P y + t • (u-P y)-y‖^2 =
      ‖P y-y‖^2 - 2*t*⟪y-P y,u-P y⟫ + t^2*‖u-P y‖^2 := by
    ip_norm
    ring
  rw [diff] at minv
  apply le_of_mul_le_mul_left _ ht
  linarith only [minv,model]

theorem envelope_curv {β : ℝ} {C : Set E} {ψ : E → ℝ} {P : E → E}
    (hb : 0 ≤ β) (hc : StrongOn β C ψ) (hp : Prox C ψ P) :
    Curv (β/(1+β)) 1 (envF ψ P) (residual P) := by
  have den : 0 < 1+β := by linarith
  intro x y
  have lo := prox_model hb hc hp y (hp x).1
  have hi := (hp x).2 (P y) (hp y).1
  have a :
      2*(envF ψ P x-envF ψ P y-⟪residual P y,x-y⟫)-β/(1+β)*‖x-y‖^2 =
      (2*(ψ (P x)-ψ (P y))-(2*⟪y-P y,P x-P y⟫+β*‖P x-P y‖^2)) +
       ‖(1+β) • (P x-P y)-(x-y)‖^2/(1+β) := by
    unfold envF residual
    ip_norm
    field_simp
    ring
  have b : 1*‖x-y‖^2-2*(envF ψ P x-envF ψ P y-⟪residual P y,x-y⟫) =
      (2*ψ (P y)+‖P y-x‖^2)-(2*ψ (P x)+‖P x-x‖^2) := by
    unfold envF residual
    ip_norm
    ring
  constructor
  · apply sub_nonneg.mp
    rw [a]
    exact add_nonneg (sub_nonneg.mpr lo) (div_nonneg (sq_nonneg _) den.le)
  · apply sub_nonneg.mp
    rw [b]
    exact sub_nonneg.mpr hi

omit [InnerProductSpace ℝ E] in
theorem envelope_min {C : Set E} {ψ : E → ℝ} {P : E → E} {s : E}
    (hp : Prox C ψ P) (hs : s ∈ C) (hm : ∀ y ∈ C, ψ s ≤ ψ y) :
    (∀ y, envF ψ P s ≤ envF ψ P y) ∧ envF ψ P s = ψ s := by
  have lo (x : E) : ψ s ≤ envF ψ P x := by
    unfold envF
    linarith only [hm (P x) (hp x).1,sq_nonneg ‖P x-x‖]
  have hi := (hp s).2 s hs
  rw [sub_self,norm_zero] at hi
  have eq : envF ψ P s = ψ s := by
    apply le_antisymm _ (lo s)
    unfold envF
    linarith only [hi]
  exact ⟨fun y => eq.le.trans (lo y),eq⟩

theorem prox_upper {β h R : ℝ} {C : Set E} {ψ : E → ℝ} {P : E → E}
    (hb : 0 ≤ β) (hc : StrongOn β C ψ) (hp : Prox C ψ P)
    (hh : 0 ≤ h) (hh2 : h ≤ 2) {s x : E}
    (hs : s ∈ C) (hm : ∀ y ∈ C, ψ s ≤ ψ y) (hx : ‖x-s‖ ≤ R) (n : ℕ) :
    ‖residual P (run h (residual P) x n)‖ ≤ R*curve n h (β/(1+β)) := by
  have den : 0 < 1+β := by linarith
  have hk := div_nonneg hb den.le
  have hk1 : β/(1+β) ≤ 1 := (div_le_one den).mpr (by linarith)
  simpa only [div_one,one_mul] using upper (envelope_curv hb hc hp) hk hk1 zero_lt_one
    hh hh2 (envelope_min hp hs hm).1 hx n

/-- Terminal pairs for psi = lambda times the original objective. -/
theorem prox_region [CompleteSpace E] {β h R : ℝ} {C : Set E} {ψ : E → ℝ} {P : E → E}
    {n : ℕ} (hb : 0 ≤ β) (hc : StrongOn β C ψ) (hp : Prox C ψ P)
    (hh : 0 < h) (hn : 0 < n) (hp0 : 0 < 1-β/(1+β)*h)
    (act : |h-1|^n ≤ prog (1-β/(1+β)*h) (h-1) n)
    {s x : E} (hs : s ∈ C) (hm : ∀ y ∈ C, ψ s ≤ ψ y) (hx : ‖x-s‖ ≤ R) :
    let y := run h (residual P) x n
    Region (a (1-β/(1+β)*h) (h-1) n) β R ‖y-P y‖ (ψ (P y)-ψ s+‖y-P y‖^2/2) := by
  have den : 0 < 1+β := by linarith
  have hk := div_nonneg hb den.le
  have hk1 : β/(1+β) < 1 := (div_lt_one den).mpr (by linarith)
  have hm' := envelope_min hp hs hm
  have aux := terminal_region ((envelope_curv hb hc hp).smooth hk zero_lt_one)
    hk hk1 hh hn hp0 act hm'.1 hx
  have t : β/(1+β)/(1-β/(1+β)) = β := by
    rw [show 1-β/(1+β) = 1/(1+β) by field_simp; ring]
    field_simp
  dsimp only at aux ⊢
  rw [t,hm'.2] at aux
  unfold residual envF at aux
  rw [norm_sub_rev (P _),add_sub_right_comm] at aux
  exact aux

end THG
