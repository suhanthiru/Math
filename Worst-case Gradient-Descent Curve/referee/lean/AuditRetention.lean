import AuditHistory
import THG.Transfer

/-! Retain the terms in the stability estimate. Work with the unit-step
data F and G and both relaxed parameters q and s. The theorem is multiplied
by the positive factor (1+r)^2 to avoid division by a stepsize. -/
noncomputable section
open THG Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 3800000
namespace Referee
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p q r s ν : ℝ} {n : ℕ}

def FloorWt (q s : ℝ) (n : ℕ) (ν : ℝ) : Prop :=
  ∀ i j, i < j → j ≤ n → ν ≤ forward q s i j ∧ ν ≤ reverseWt q s i j

theorem positive_floor (b : Balanced q s n) : ∃ ν, 0 < ν ∧ FloorWt q s n ν := by
  have ind (k : ℕ) (hk : k ≤ n) : ∃ ν, 0 < ν ∧ FloorWt q s k ν := by
    induction k with
    | zero =>
      exact ⟨1,zero_lt_one,fun i j hi hj => by omega⟩
    | succ k ih =>
      obtain ⟨c,hc,pc⟩ := ih (by omega)
      let f := fun i => min (forward q s i (k+1)) (reverseWt q s i (k+1))
      obtain ⟨a,ha,pa⟩ := Finset.exists_min_image (range (k+1)) f
        ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
      obtain ⟨fw,rv⟩ := weights_strict b (mem_range.mp ha) hk
      refine ⟨min c (f a),lt_min hc (lt_min fw rv),?_⟩
      intro i j hij hj
      rcases hj.eq_or_lt with hje|hjl
      · subst j
        exact le_min_iff.mp ((min_le_right _ _).trans (pa i (mem_range.mpr hij)))
      · obtain ⟨u,v⟩ := pc i j hij (by omega)
        exact ⟨(min_le_left _ _).trans u,(min_le_left _ _).trans v⟩
  exact ind n le_rfl

def edgeSum (q s : ℝ) (x g : ℕ → E) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range n, ∑ i ∈ range (j+1),
    (Fwd q s x g f i (j+1) / (q+s) + Fwd q s x g f (j+1) i / (q+s))

theorem floor_history (b : Balanced q s n) (flo : FloorWt q s n ν)
    {x g : ℕ → E} {f : ℕ → ℝ} (step : ∀ i, x (i+1) = x i-g i)
    (ok : ∀ i j, 0 ≤ Fwd q s x g f i j) :
    ν * edgeSum q s x g f n ≤ history q s f g n := by
  rw [exact_history b f step, edgeSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨u,v⟩ := flo i (j+1) (mem_range.mp hi) (mem_range.mp hj)
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right u (div_nonneg (ok _ _) b.b0.le))
    (mul_le_mul_of_nonneg_right v (div_nonneg (ok _ _) b.b0.le))

theorem retain_history (b : Balanced q s n) (flo : FloorWt q s n ν)
    (hb : 0 < q+r) (hrs : r ≤ s) {f : E → ℝ} {G : E → E}
    (hf : Models q r f G) (x : ℕ → E) (step : ∀ i, x (i+1) = x i-G (x i)) :
    (q+r)/(q+s)*ν * edgeSum q s x (G ∘ x) (f ∘ x) n ≤
       history q r (f ∘ x) (G ∘ x) n := by
  have qi := interp hf hb
  have hq := interp (models_relax hf le_rfl hrs) b.b0
  have fi := floor_history b flo (x := x) (g := G ∘ x) (f := f ∘ x) step
    (fun i j => hq (x i) (x j))
  have dec : ∀ i, ‖(G ∘ x) (i+1)‖^2 ≤ q^2*‖(G ∘ x) i‖^2 := by
    intro i
    have e1 := qi (x i) (x (i+1))
    have e2 := qi (x (i+1)) (x i)
    simp only [Function.comp_apply]
    rw [step i] at e1 e2 ⊢
    exact contraction b.p0 hb (hrs.trans b.rp.le) e1 e2
  have e : (q+s)*history q r (f ∘ x) (G ∘ x) n =
      (q+r)*history q s (f ∘ x) (G ∘ x) n + (s-r)*loss q (G ∘ x) n := by
    unfold history loss a t
    rw [← S_closed b.p0]
    ring
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div, div_le_iff₀ b.b0]
  linarith only [e,mul_le_mul_of_nonneg_left fi hb.le,
    mul_nonneg (sub_nonneg.mpr hrs) (loss_nonneg b.p0 dec n)]

theorem terminal_retention {x u : E} {v : ℝ}
    (fw : 0 ≤ I 1 r x 0 u 0 v 0)
    (bw : 0 ≤ I 1 r 0 x 0 u 0 v) :
    ‖(1+r) • x-u‖^2 ≤ (1+r)^2*‖x‖^2 - ‖u‖^2 := by
  have h := add_nonneg fw bw
  rw [pair_I] at h
  have eq : (1+r)^2*‖x‖^2 - ‖u‖^2 - ‖(1+r) • x-u‖^2 =
      2*⟪V r x 0 u 0,U 1 x 0 u 0⟫ := by
    unfold V U
    ip_norm
    ring
  exact sub_nonneg.mp (eq.symm ▸ h)

/-- Appendix A, (A.1) times h^2. Here G = h e, 1+r = h,
a q r n = 1/Γ and ω = (q+r)/(q+s) * ν for the auxiliary pair in the note.
The formal statement also permits decreasing the lower and increasing the
upper curvature simultaneously, using a q r n as the coefficient. -/
theorem retain (b : Balanced q s n) (flo : FloorWt q s n ν)
    (hp : p ≤ 1) (hb : 0 < p+r) (hpq : p ≤ q) (hrs : r ≤ s)
    {f : E → ℝ} {G : E → E} (hf : Models p r f G) (f0 : f 0 = 0) (g0 : G 0 = 0)
    (x : ℕ → E) (step : ∀ i, x (i+1) = x i-G (x i)) (R : ℝ) :
    (1+r)^2*(R^2-‖x 0‖^2) + t q n*‖(1+r) • x n-G (x n)‖^2 +
        (1+r)*((q+r)/(q+s)*ν) * edgeSum q s x (G ∘ x) (f ∘ x) n ≤
      (1+r)^2*R^2-(a q r n)^2*‖G (x n)‖^2 := by
  have hr : 0 < 1+r := by linarith
  have hqr : 0 < q+r := by linarith
  have relaxed := models_relax hf hpq le_rfl
  have H := retain_history b flo hqr hrs relaxed x step
  have star (i) : 0 ≤ I q r 0 (x i) 0 ((G ∘ x) i) 0 ((f ∘ x) i) := by
    simpa only [f0,g0] using interp relaxed hqr 0 (x i)
  have dist := distance b.p0 (x := x) (g := G ∘ x) (f := f ∘ x) step star n
  have term := interp (models_relax hf hp le_rfl) hr
  have fw := term (x n) 0
  have bw := term 0 (x n)
  rw [f0,g0] at fw bw
  have gf := (terminal le_rfl hr hr fw bw).1
  have gx := terminal_retention fw bw
  have ss := S_nonneg b.p0 n
  have tq : 0 ≤ t q n := by have := b.p0; unfold t; positivity
  have eq : (a q r n)^2 = t q n + (q+r)*S q n + (1+r)*S q n*a q r n := by
    unfold a t
    rw [← S_closed b.p0]
    ring
  rw [eq]
  unfold history at H
  simp only [Function.comp_apply] at dist H
  linarith only [mul_le_mul_of_nonneg_left dist hr.le, mul_le_mul_of_nonneg_left H hr.le,
    mul_le_mul_of_nonneg_left gf (mul_nonneg hqr.le ss),
    mul_le_mul_of_nonneg_left gx tq]

#print axioms Referee.positive_floor
#print axioms Referee.retain
end Referee
