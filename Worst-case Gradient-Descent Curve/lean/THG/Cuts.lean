import THG.Scalar

/-! Weighted sums of directed interpolation inequalities. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped RealInnerProductSpace
open Finset
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ws (p : ℝ) (v : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, w p i * v i

def energy (p r : ℝ) (f : ℕ → ℝ) (g : ℕ → E) (n : ℕ) :=
  2*(p+r)*(ws p f n - S p n*f n) - r*ws p (fun i => ‖g i‖^2) n +
    (S p n-T r n)*‖g n‖^2

def history (p r : ℝ) (f : ℕ → ℝ) (g : ℕ → E) (n : ℕ) :=
  2*(p+r)*(ws p f n - S p n*f n) - r*ws p (fun i => ‖g i‖^2) n -
    S p n*a p r n*‖g n‖^2

omit [InnerProductSpace ℝ E] in
theorem energy_diff {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (f : ℕ → ℝ) (g : ℕ → E) (j : ℕ) :
    energy p r f g (j+1) - energy p r f g j =
      S p (j+1)*((p+r)*(2*(f j-f (j+1)) + (r-1)*‖g j‖^2)
        - r^2*‖g j‖^2 + ‖g (j+1)‖^2) +
      T r (j+1)*(r^2*‖g j‖^2-‖g (j+1)‖^2) := by
  unfold energy ws
  simp only [sum_range_succ]
  rw [← S_diff hp j,
    show T r j = r^2*T r (j+1) - 1 + r by linarith [T_succ hr j],
    show S p j = p*S p (j+1) - 1 by linarith [S_succ hp j]]
  ring

def accum (α : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range j, (α (i+1)-α i) * L i j

def shift (α : ℕ → ℝ) (z : ℕ → E) (j : ℕ) :=
  ∑ i ∈ range j, (α (i+1)-α i) • (z i-z j)

theorem accum_nonneg (α : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (j : ℕ)
    (hα : ∀ i, i < j → α i ≤ α (i+1)) (hL : ∀ i, i < j → 0 ≤ L i j) :
    0 ≤ accum α L j :=
  sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (hα i (mem_range.mp hi)))
    (hL i (mem_range.mp hi))

theorem accum_step {α : ℕ → ℝ} (hα : α 0 = 0) {L : ℕ → ℕ → ℝ} (j : ℕ)
    (z : ℕ → E) (u : E)
    (step : ∀ i, L i (j+1) = L i j + L j (j+1) + 2*⟪z i-z j,u⟫) :
    accum α L (j+1) - accum α L j =
    α (j+1)*L j (j+1) + 2*⟪shift α z j,u⟫ := by
  unfold accum shift
  rw [sum_range_succ, sum_inner]
  have h : (∑ i ∈ range j, (α (i+1)-α i)*L i (j+1)) =
      (∑ i ∈ range j, (α (i+1)-α i)*L i j) +
      (∑ i ∈ range j, (α (i+1)-α i))*L j (j+1) +
      2*(∑ i ∈ range j, ⟪(α (i+1)-α i) • (z i-z j),u⟫) := by
    rw [Finset.sum_mul,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [step i, real_inner_smul_left]
    ring
  rw [h,Finset.sum_range_sub α,hα]
  ring

theorem shift_step {α : ℕ → ℝ} (hα : α 0 = 0) (z : ℕ → E) (j : ℕ) :
    shift α z (j+1) = shift α z j + α (j+1) • (z j-z (j+1)) := by
  unfold shift
  rw [sum_range_succ]
  have h : (∑ i ∈ range j, (α (i+1)-α i) • (z i-z (j+1))) =
      (∑ i ∈ range j, (α (i+1)-α i) • (z i-z j)) +
      (∑ i ∈ range j, (α (i+1)-α i)) • (z j-z (j+1)) := by
    rw [Finset.sum_smul, ← sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    module
  rw [h,Finset.sum_range_sub α,hα]
  module

def zV (r : ℝ) (x g : ℕ → E) (i : ℕ) := (1+r) • x i-g i
def zU (p : ℝ) (x g : ℕ → E) (i : ℕ) := g i-(1-p) • x i
def Fwd (p r : ℝ) (x g : ℕ → E) (f : ℕ → ℝ) (i j : ℕ) :=
  I p r (x i) (x j) (g i) (g j) (f i) (f j)
def Bwd (p r : ℝ) (x g : ℕ → E) (f : ℕ → ℝ) (i j : ℕ) :=
  Fwd p r x g f j i

theorem Vdiff (r : ℝ) (x g : ℕ → E) (i j : ℕ) :
    zV r x g i-zV r x g j = V r (x i) (x j) (g i) (g j) := by
  unfold zV V
  module

theorem Udiff (p : ℝ) (x g : ℕ → E) (i j : ℕ) :
    zU p x g i-zU p x g j = U p (x i) (x j) (g i) (g j) := by
  unfold zU U
  module

theorem fwd_step {α : ℕ → ℝ} (hα : α 0 = 0) (p r : ℝ)
    (x g : ℕ → E) (f : ℕ → ℝ) (j : ℕ) (step : x (j+1) = x j-g j) :
    accum α (Fwd p r x g f) (j+1) - accum α (Fwd p r x g f) j =
      α (j+1)*Fwd p r x g f j (j+1) +
      2*⟪shift α (zV r x g) j,p • g j-g (j+1)⟫ := by
  apply accum_step hα
  intro i
  unfold Fwd
  rw [Vdiff,split_I p r (x i) (x j) (x (j+1)) (g i) (g j) (g (j+1))
    (f i) (f j) (f (j+1)),step,step_U]

theorem bwd_step {α : ℕ → ℝ} (hα : α 0 = 0) (p r : ℝ)
    (x g : ℕ → E) (f : ℕ → ℝ) (j : ℕ) (step : x (j+1) = x j-g j) :
    accum α (Bwd p r x g f) (j+1) - accum α (Bwd p r x g f) j =
      α (j+1)*Bwd p r x g f j (j+1) +
      2*⟪shift α (zU p x g) j,r • g j+g (j+1)⟫ := by
  apply accum_step hα
  intro i
  unfold Bwd Fwd
  have e1 : V r (x (j+1)) (x j) (g (j+1)) (g j) =
      -(r • g j+g (j+1)) := by rw [step]; unfold V; module
  have e2 : U p (x j) (x i) (g j) (g i) = -(zU p x g i-zU p x g j) := by
    unfold U zU
    module
  rw [split_I p r (x (j+1)) (x j) (x i) (g (j+1)) (g j) (g i)
    (f (j+1)) (f j) (f i),e1,e2,inner_neg_left,inner_neg_right,neg_neg,
      real_inner_comm (zU p x g i-zU p x g j)]
  ring

/-- The entire mixed-product cancellation at one cut. -/
theorem cancel (p r α β ξ δ : ℝ) (u v Z : E) (f0 f1 : ℝ) :
    β*(α*((p+r)*(2*(f0-f1)+(r-1)*‖u‖^2)-‖r • u+v‖^2)+2*⟪Z,p • u-v⟫) +
    δ*(ξ*(2*⟪r • u+v,p • u-v⟫-((p+r)*(2*(f0-f1)+(r-1)*‖u‖^2)-‖r • u+v‖^2)) +
       2*⟪Z-(p*ξ-r*α) • u,r • u+v⟫) +
    2*(β-δ)*⟪Z + α • (r • u+v),v⟫ - 2*(p*β+r*δ)*⟪Z,u⟫ =
    (α*β-ξ*δ)*((p+r)*(2*(f0-f1)+(r-1)*‖u‖^2)-r^2*‖u‖^2+‖v‖^2) +
    2*(α*δ)*(r^2*‖u‖^2-‖v‖^2) := by
  ip_norm
  ring

end THG
