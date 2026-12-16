import THG.Transfer

/-! Equality forces saturation of every history constraint at balance.
This proof uses strictness of the coefficient differences, with the two
endpoints treated separately. -/
noncomputable section
set_option maxHeartbeats 2500000
open scoped RealInnerProductSpace
open Finset
namespace THG

private theorem zero_entry {α : ℕ → ℝ} {L : ℕ → ℕ → ℝ} {i j : ℕ}
    (hα : ∀ k, k < j → α k < α (k+1)) (hL : ∀ k, k < j → 0 ≤ L k j)
    (he : accum α L j = 0) (hij : i < j) : L i j = 0 := by
  apply le_antisymm _ (hL i hij)
  have one : (α (i+1)-α i)*L i j ≤ accum α L j :=
    single_le_sum (f := fun k => (α (k+1)-α k)*L k j)
      (fun k hk => mul_nonneg (sub_nonneg.mpr (hα k (mem_range.mp hk)).le)
        (hL k (mem_range.mp hk))) (mem_range.mpr hij)
  rw [he] at one
  exact nonpos_of_mul_nonpos_right one (sub_pos.mpr (hα i hij))

private theorem zero_pair {x y s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < s) (ht : 0 < t) (he : s*x+t*y ≤ 0) : x = 0 ∧ y = 0 := by
  constructor
  · exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith [mul_nonneg ht.le hy]) hs) hx
  · exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith [mul_nonneg hs.le hx]) ht) hy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Balanced.saturated {p r : ℝ} {n : ℕ} (h : Balanced p r n)
    {x g : ℕ → E} {f : ℕ → ℝ} (step : ∀ i, x (i+1) = x i-g i)
    (q : ∀ i j, 0 ≤ Fwd p r x g f i j)
    (he : history p r f g n = 0) :
    ∀ i j, i ≤ n → j ≤ n → Fwd p r x g f i j = 0 := by
  let P := accum (A p r) (Fwd p r x g f)
  let R := accum (C p r) (Bwd p r x g f)
  let Z := shift (A p r) (zV r x g)
  let rem := fun j => (p+r)*energy p r f g j - (B p r j*P j + D p r j*R j +
    2*(B p r j-D p r j)*⟪Z j,g j⟫)
  have hp : ∀ j, j ≤ n → 0 ≤ P j := fun j hj =>
    accum_nonneg _ _ _ (fun i hi => (h.Ainc (hi.trans_le hj)).le) (fun i _ => q i j)
  have hr : ∀ j, j ≤ n → 0 ≤ R j := fun j hj =>
    accum_nonneg _ _ _ (fun i hi => (h.Cinc (hi.trans_le hj)).le) (fun i _ => q j i)
  have diff : ∀ j, j < n → rem (j+1)-rem j =
      (B p r j-B p r (j+1))*P j + (D p r j-D p r (j+1))*R j := by
    intro j hj
    have link : 2*(p*B p r (j+1)+r*D p r (j+1))*⟪Z j,g j⟫ =
        2*(B p r j-D p r j)*⟪Z j,g j⟫ := by
      by_cases hz : j = 0
      · simp [hz,Z,shift]
      · rw [h.linkBD (Nat.pos_of_ne_zero hz)]
    dsimp only [rem,P,R,Z] at link ⊢
    linarith only [h.cut_eq step f hj,link]
  have mono : ∀ i j, i ≤ j → j ≤ n → rem i ≤ rem j := by
    intro i j ij jn
    induction j with
    | zero => simp [Nat.eq_zero_of_le_zero ij]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le ij with hj|hj
      · rw [hj]
      apply le_trans (ih (by omega) (by omega))
      apply sub_nonneg.mp
      rw [diff j jn]
      by_cases hz : j = 0
      · simp [hz,P,R,accum]
      have h0 := Nat.pos_of_ne_zero hz
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (h.Bdec h0 jn).le) (hp j (by omega)))
        (mul_nonneg (sub_nonneg.mpr (h.Ddec h0 jn).le) (hr j (by omega)))
  have base : rem 0 = 0 := by simp [rem,energy,ws,P,R,Z,accum,shift]
  have eq : energy p r f g n = 0 := by
    rw [← he]
    unfold energy history
    rw [h.endpoint]
    ring
  have en : rem n = -(B p r n*P n+D p r n*R n) := by
    simp [rem,eq,h.finish]
  have endval : rem n ≤ 0 := by
    rw [en]
    exact neg_nonpos.mpr (add_nonneg
      (mul_nonneg (h.Bpos h.nr le_rfl).le (hp n le_rfl))
      (mul_nonneg (h.Dpos h.nr le_rfl).le (hr n le_rfl)))
  have allzero : ∀ j, j ≤ n → rem j = 0 := by
    intro j hj
    have lo := mono 0 j (by omega) hj
    have hi := mono j n hj le_rfl
    linarith
  have both : ∀ j, 0 < j → j ≤ n → P j = 0 ∧ R j = 0 := by
    intro j hj jn
    rcases Nat.eq_or_lt_of_le jn with hlast|hinner
    · subst j
      exact zero_pair (hp n le_rfl) (hr n le_rfl) (h.Bpos hj le_rfl) (h.Dpos hj le_rfl)
        (by linarith [allzero n le_rfl])
    · have d := diff j hinner
      rw [allzero (j+1) hinner,allzero j jn] at d
      exact zero_pair (hp j jn) (hr j jn) (sub_pos.mpr (h.Bdec hj hinner))
        (sub_pos.mpr (h.Ddec hj hinner)) (by linarith)
  intro i j hi hj
  rcases lt_trichotomy i j with hij|hij|hij
  · exact zero_entry (α := A p r) (L := Fwd p r x g f)
      (fun k hk => h.Ainc (hk.trans_le hj)) (fun k _ => q k j)
      (both j (by omega) hj).1 hij
  · subst i
    simp [Fwd,I]
  · exact zero_entry (α := C p r) (L := Bwd p r x g f)
      (fun k hk => h.Cinc (hk.trans_le hi)) (fun k _ => q i k)
      (both i (by omega) hi).2 hij

end THG
