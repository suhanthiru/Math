import THG.Weights
import THG.Cuts

/-! An induction over the cuts that proves the weighted history inequality. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped RealInnerProductSpace
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Balanced
variable {p r : ℝ} {n : ℕ} (h : Balanced p r n)
    {x g : ℕ → E} {f : ℕ → ℝ} (step : ∀ i, x (i+1) = x i-g i)
include h step

theorem shifts {j : ℕ} (hj : j ≤ n) :
    shift (C p r) (zU p x g) j =
    shift (A p r) (zV r x g) j - (A p r j+C p r j) • g j := by
  induction j with
  | zero => simp [shift]
  | succ j ih =>
    rw [shift_step (C_zero _ _),shift_step (A_zero _ _),ih (by omega),
      Udiff,Vdiff,step j,step_U,step_V,← h.linkAC hj]
    module

theorem cut_eq (f : ℕ → ℝ) {j : ℕ} (hj : j < n) :
    (p+r)*(energy p r f g (j+1)-energy p r f g j) =
    B p r (j+1)*(accum (A p r) (Fwd p r x g f) (j+1)-accum (A p r) (Fwd p r x g f) j) +
    D p r (j+1)*(accum (C p r) (Bwd p r x g f) (j+1)-accum (C p r) (Bwd p r x g f) j) +
    2*(B p r (j+1)-D p r (j+1))*⟪shift (A p r) (zV r x g) (j+1),g (j+1)⟫ -
    2*(p*B p r (j+1)+r*D p r (j+1))*⟪shift (A p r) (zV r x g) j,g j⟫ := by
  have fw : Fwd p r x g f j (j+1) =
      (p+r)*(2*(f j-f (j+1))+(r-1)*‖g j‖^2)-‖r • g j+g (j+1)‖^2 := by
    unfold Fwd
    rw [step j,step_I]
  have bw : Bwd p r x g f j (j+1) =
      2*⟪r • g j+g (j+1),p • g j-g (j+1)⟫ - Fwd p r x g f j (j+1) := by
    apply eq_sub_of_add_eq
    rw [add_comm]
    unfold Bwd Fwd
    rw [pair_I,step j,step_V,step_U]
  obtain ⟨prod1,prod2⟩ := h.products (Nat.succ_pos j) hj
  rw [fwd_step (A_zero _ _) p r x g f j (step j),bwd_step (C_zero _ _) p r x g f j (step j),
    bw,fw,h.shifts step hj.le,← h.linkAC hj,shift_step (A_zero _ _),Vdiff,step j,step_V,
    cancel,prod1,prod2,energy_diff h.p0 h.r0]
  ring

theorem inequality
    (q : ∀ i j, 0 ≤ Fwd p r x g f i j) :
    0 ≤ history p r f g n := by
  let P := accum (A p r) (Fwd p r x g f)
  let R := accum (C p r) (Bwd p r x g f)
  let Z := shift (A p r) (zV r x g)
  have ppos : ∀ j, j ≤ n → 0 ≤ P j := fun j hj =>
    accum_nonneg _ _ _ (fun i hi => (h.Ainc (hi.trans_le hj)).le) (fun i _ => q i j)
  have rpos : ∀ j, j ≤ n → 0 ≤ R j := fun j hj =>
    accum_nonneg _ _ _ (fun i hi => (h.Cinc (hi.trans_le hj)).le) (fun i _ => q j i)
  have ind : ∀ j, j ≤ n →
      B p r j*P j + D p r j*R j + 2*(B p r j-D p r j)*⟪Z j,g j⟫ ≤
        (p+r)*energy p r f g j := by
    intro j hj
    induction j with
    | zero => simp [P,R,Z,accum,shift,energy,ws]
    | succ j ih =>
      have step0 :
          B p r (j+1)*P j + D p r (j+1)*R j +
          2*(p*B p r (j+1)+r*D p r (j+1))*⟪Z j,g j⟫ ≤
          (p+r)*energy p r f g j := by
        by_cases hzero : j = 0
        · simp [hzero,P,R,Z,accum,shift,energy,ws]
        · have hj0 := Nat.pos_of_ne_zero hzero
          rw [← h.linkBD hj0]
          exact le_trans (add_le_add_right
            (add_le_add (mul_le_mul_of_nonneg_right (h.Bdec hj0 hj).le (ppos j (by omega)))
              (mul_le_mul_of_nonneg_right (h.Ddec hj0 hj).le (rpos j (by omega)))) _) (ih (by omega))
      dsimp only [P,R,Z] at step0 ⊢
      linarith only [step0, h.cut_eq step f hj]
  have last := ind n le_rfl
  rw [h.finish, sub_self, mul_zero, zero_mul, add_zero] at last
  have e : history p r f g n = energy p r f g n := by
    unfold history energy
    rw [h.endpoint]
    ring
  rw [e]
  exact nonneg_of_mul_nonneg_right
    (le_trans (add_nonneg (mul_nonneg (h.Dpos h.nr le_rfl).le (ppos n le_rfl))
      (mul_nonneg (h.Dpos h.nr le_rfl).le (rpos n le_rfl))) last) h.b0

end Balanced
end THG
