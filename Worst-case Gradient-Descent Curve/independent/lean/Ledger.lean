import Flow

/-! Transfer the history bound using a single accumulated gradient
inequality. The final step uses only the two actual terminal tests. -/
noncomputable section
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
namespace CheckGD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p r q t : ℝ} {n i : ℕ} {Z : ℕ → Jet E}

def credit (p : ℝ) (Z : ℕ → Jet E) (j : ℕ) :=
  ∑ i ∈ Finset.range j, pay p i*‖(Z i).g‖^2

omit [InnerProductSpace ℝ E] in
theorem accumulate (hp : 0 < p) (dec : ∀ i < n, ‖(Z (i+1)).g‖^2 ≤ p^2*‖(Z i).g‖^2) :
    S p n*pay p n*‖(Z n).g‖^2 ≤ credit p Z n := by
  induction n with
  | zero => simp [credit]
  | succ k ih =>
    have ht := ih fun i hi => dec i (hi.trans (Nat.lt_succ_self _))
    have e : S p (k+1)*pay p (k+1)*p^2 = (1+S p k)*pay p k := by
      rw [← S_link hp k,← pay_succ hp k]
      ring
    have cmp := mul_le_mul_of_nonneg_left (dec k (Nat.lt_succ_self _))
      (mul_nonneg (S_nonneg hp (k+1)) (pay_pos hp (k+1)).le)
    rw [← mul_assoc,e] at cmp
    unfold credit at ht ⊢
    rw [Finset.sum_range_succ]
    linarith only [ht,cmp]

omit [InnerProductSpace ℝ E] in
theorem move (hp : 0 < p) (r t : ℝ) (Z : ℕ → Jet E) (n : ℕ) :
    (p+t)*history p r Z n = (p+r)*history p t Z n +
      (t-r)*(credit p Z n - S p n * pay p n * ‖(Z n).g‖^2) := by
  have id : (p+t)*account p r Z n - (p+r)*account p t Z n = (t-r)*credit p Z n := by
    unfold account credit
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pay_succ hp i]
    ring
  unfold history A
  rw [S_geom hp]
  linarith only [id]

theorem first (B : Balanced p t n) (hb : 0 < p+r) (ht : r ≤ t)
    (step : Walk Z n) (ok : Feasible p r Z n) : 0 ≤ history p r Z n := by
  have aux : Feasible p t Z n := fun i hi j hj => raise hb ht (ok i hi j hj)
  have cmp := balanced_history B step aux
  have dec (i : ℕ) (hi : i < n) : ‖(Z (i+1)).g‖^2 ≤ p^2*‖(Z i).g‖^2 :=
    decrease hb B.ppos (ht.trans B.rp.le) (step i hi)
      (ok i hi.le _ hi) (ok _ hi i hi.le)
  apply nonneg_of_mul_nonneg_right _ (add_pos B.ppos B.rpos)
  rw [move B.ppos r t]
  exact add_nonneg (mul_nonneg hb.le cmp)
    (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (accumulate B.ppos dec)))

theorem last (B : Balanced q r n) (hb : 0 < p+r) (hq : p ≤ q)
    (step : Walk Z n) (ok : Feasible p r Z n) : 0 ≤ history q r Z n :=
  balanced_history B step (fun i hi j hj => lower hb hq (ok i hi j hj))

theorem spent (hp : 0 < p) (step : Walk Z n)
    (star : ∀ i ≤ n, 0 ≤ slack p r origin (Z i)) :
    account p r Z n ≤ (1+r)*‖(Z 0).x‖^2 -
      (1+r)*pay p n*‖(Z n).x‖^2 := by
  induction n with
  | zero => simp [account]
  | succ i ih =>
    have prior := ih (fun k hk => step k (hk.trans (Nat.lt_succ_self _)))
      (fun j hj => star j (hj.trans (Nat.le_succ i)))
    have e := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (star i (Nat.le_succ i))).trans_eq
        (cost p r (step i (Nat.lt_succ_self i))).symm) (pay_pos hp (i+1)).le
    unfold account at prior ⊢
    rw [Finset.sum_range_succ]
    rw [← pay_succ hp i] at prior
    linarith only [e,prior]

theorem close_bound (hp : 0 < p) (hb : 0 < p+r) (hh : 0 < 1+r)
    (step : Walk Z n) (star : ∀ i ≤ n, 0 ≤ slack p r origin (Z i))
    (hist : 0 ≤ history p r Z n)
    (distance : ‖(Z n).g‖^2 ≤ (1+r)^2 * ‖(Z n).x‖^2)
    (value : ‖(Z n).g‖^2 ≤ 2*(1+r)*(Z n).f) :
    A p r n*‖(Z n).g‖ ≤ (1+r)*‖(Z 0).x‖ := by
  have c := spent hp step star
  unfold history at hist
  have eq : (A p r n)^2 = pay p n + (p+r)*S p n + (1+r)*S p n*A p r n := by
    rw [S_geom hp]
    unfold A
    ring
  have le : (A p r n*‖(Z n).g‖)^2 ≤ ((1+r)*‖(Z 0).x‖)^2 := by
    rw [mul_pow,mul_pow,eq]
    linarith only [mul_nonneg hh.le hist,mul_le_mul_of_nonneg_left c hh.le,
      mul_le_mul_of_nonneg_left distance (pay_pos hp n).le,
      mul_le_mul_of_nonneg_left value (mul_nonneg hb.le (S_nonneg hp n))]
  exact le_of_sq_le_sq le (mul_nonneg hh.le (norm_nonneg _))

/-- The endpoint r = 1 needs no balanced pair. -/
theorem endpoint (hb : 0 < p+1) (hp : p ≤ 1) (step : Walk Z n)
    (ok : Feasible p 1 Z n) : ‖(Z n).g‖ ≤ ‖(Z 0).g‖ := by
  induction n with
  | zero => exact le_rfl
  | succ i ih =>
    have pr := ih (fun k hk => step k (hk.trans (Nat.lt_succ_self _)))
      (fun k hk j hj => ok k (hk.trans (Nat.le_succ i)) j (hj.trans (Nat.le_succ i)))
    have e : (p+1)*(‖(Z i).g‖^2-‖(Z (i+1)).g‖^2) =
        slack p 1 (Z i) (Z (i+1)) + slack p 1 (Z (i+1)) (Z i) +
        (1-p)*‖V 1 (Z i) (Z (i+1))‖^2 := by
      have u := step i (Nat.lt_succ_self i)
      rw [sector,nearV 1 u,nearU p u]
      jet_expand
      ring
    have nn := add_nonneg (add_nonneg (ok i (Nat.le_succ i) _ le_rfl)
      (ok _ le_rfl i (Nat.le_succ i))) (mul_nonneg (sub_nonneg.mpr hp)
        (sq_nonneg ‖V 1 (Z i) (Z (i+1))‖))
    rw [← e] at nn
    exact (le_of_sq_le_sq (sub_nonneg.mp (nonneg_of_mul_nonneg_right nn hb))
      (norm_nonneg _)).trans pr

end CheckGD
