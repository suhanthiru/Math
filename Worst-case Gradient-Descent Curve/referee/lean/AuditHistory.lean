import THG.History

/-! Check the *equality* with the displayed individual weights, including
the last differences. The submitted proof uses a cut-by-cut inequality.
No interpolation, model or optimality hypothesis occurs in the identity. -/
noncomputable section
open Finset THG
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000
namespace Referee
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p r : ℝ} {n : ℕ} (h : Balanced p r n)
  {x g : ℕ → E} (f : ℕ → ℝ) (step : ∀ i, x (i+1) = x i-g i)

def forward (p r : ℝ) (i j : ℕ) := (A p r (i+1)-A p r i)*(B p r j-B p r (j+1))
def reverseWt (p r : ℝ) (i j : ℕ) := (C p r (i+1)-C p r i)*(D p r j-D p r (j+1))

include h in
theorem last_weights : B p r (n+1) = 0 ∧ D p r (n+1) = 0 := by
  have he : scale p r (n+1) = 0 := by
    rw [scale, if_neg h.nr.ne', h.eqn, sub_self, mul_zero, zero_div]
  simp [B,D,he]

include h in
theorem weights_strict {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    0 < forward p r i j ∧ 0 < reverseWt p r i j := by
  have j0 : 0 < j := by omega
  have dif : B p r (j+1) < B p r j ∧ D p r (j+1) < D p r j := by
    rcases hj.eq_or_lt with rfl|hlt
    · rw [(last_weights h).1,(last_weights h).2]
      exact ⟨h.Bpos j0 le_rfl,h.Dpos j0 le_rfl⟩
    · exact ⟨h.Bdec j0 hlt,h.Ddec j0 hlt⟩
  exact ⟨mul_pos (sub_pos.mpr (h.Ainc (hij.trans_le hj))) (sub_pos.mpr dif.1),
    mul_pos (sub_pos.mpr (h.Cinc (hij.trans_le hj))) (sub_pos.mpr dif.2)⟩

/-- Accumulated certificate after endpoint j, keeping boundary terms. -/
def carry (p r : ℝ) (x g : ℕ → E) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (p+r)*energy p r f g j -
  2*(B p r j-D p r j)*⟪shift (A p r) (zV r x g) j,g j⟫ -
  B p r (j+1)*accum (A p r) (Fwd p r x g f) j -
  D p r (j+1)*accum (C p r) (Bwd p r x g f) j

include h step in
theorem carry_sum {k : ℕ} (hk : k ≤ n) :
    carry p r x g f k =
    ∑ j ∈ range k, ((B p r (j+1)-B p r (j+2))*accum (A p r) (Fwd p r x g f) (j+1) +
      (D p r (j+1)-D p r (j+2))*accum (C p r) (Bwd p r x g f) (j+1)) := by
  induction k with
  | zero => simp [carry,energy,accum,shift,ws]
  | succ j ih =>
    have link : 2*(p*B p r (j+1)+r*D p r (j+1))*⟪shift (A p r) (zV r x g) j,g j⟫ =
        2*(B p r j-D p r j)*⟪shift (A p r) (zV r x g) j,g j⟫ := by
      by_cases z : j = 0
      · simp [z,shift]
      rw [← h.linkBD (Nat.pos_of_ne_zero z)]
    rw [sum_range_succ,← ih (by omega)]
    have cut := h.cut_eq step f (show j < n from hk)
    rw [link] at cut
    unfold carry
    linarith only [cut]

include h step in
theorem exact_history :
    history p r f g n =
    ∑ j ∈ range n, ∑ i ∈ range (j+1),
      (forward p r i (j+1) * (Fwd p r x g f i (j+1) / (p+r)) +
       reverseWt p r i (j+1) * (Fwd p r x g f (j+1) i / (p+r))) := by
  have endeq : carry p r x g f n = (p+r)*history p r f g n := by
    unfold carry
    rw [(last_weights h).1,(last_weights h).2, h.finish]
    unfold history energy
    rw [h.endpoint]
    ring
  apply mul_left_cancel₀ h.b0.ne'
  rw [← endeq,carry_sum h f step le_rfl, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold accum
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hb := h.b0
  unfold forward reverseWt Bwd
  field_simp

#print axioms Referee.weights_strict
#print axioms Referee.exact_history
end Referee
