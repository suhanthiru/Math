import FiniteEstimate

/-! Directed minimizer comparisons. In dimension one, omitting the single
terminal-to-minimizer comparison defeats the progress-branch bound, even
when retaining every other directed inequality. These are relaxed data.
-/
noncomputable section
set_option maxHeartbeats 1800000
namespace CheckGD.Direction
variable {p r : ℝ} {n i : ℕ}

def outer (p r x : ℝ) : Jet ℝ :=
  ⟨x,(1-p)*x+(p+r),(1-p)*x^2/2+(p+r)*(x-1/2)⟩

def path (p r : ℝ) (n i : ℕ) : Jet ℝ :=
  outer p r (A p r (n-i) - (1+r)/2*p^i)

theorem contacts (p r u v : ℝ) :
    slack p r (outer p r u) (outer p r v) = 0 ∧
    slack p r origin (outer p r u) = 0 ∧
    slack p r (outer p r u) origin = 2*(p+r)^2*(u-1) := by
  have scalar (a b : ℝ) : inner ℝ a b = b*a := rfl
  simp only [slack,outer,origin,U,Real.norm_eq_abs,sq_abs,scalar,smul_eq_mul]
  exact ⟨by ring,by ring,by ring⟩

theorem follows (hp : 0 < p) (r : ℝ) (n : ℕ) : Walk (path p r n) n := by
  intro i hi
  have pos : n-i=n-(i+1)+1 := by omega
  simp only [path,outer]
  rw [pos,pow_succ]
  linarith only [A_link hp r (n-(i+1))]

theorem positive (hp : 0 < p) (hp1 : p ≤ 1) (hh : 0 < 1+r) (hi : i < n) :
    1 < A p r (n-i)-(1+r)/2*p^i := by
  have e : n-i=n-(i+1)+1 := by omega
  rw [e]
  have hpow : 1 ≤ pay p (n-(i+1)+1) := one_le_pow₀ ((one_le_inv₀ hp).mpr hp1)
  have hs : 1 ≤ S p (n-(i+1)+1) := by
    rw [S_succ]
    exact hpow.trans (le_add_of_nonneg_left (S_nonneg hp _))
  unfold A
  linarith only [hh,mul_le_mul_of_nonneg_left hs hh.le,
    mul_le_mul_of_nonneg_left (pow_le_one₀ hp.le hp1 (n := i)) hh.le]

theorem excess (hp : 0 < p) (hb : 0 < p+r) (hr : r ≤ 1)
    (hh : 0 < 1+r) (hwin : factor p r n = (A p r n)⁻¹) :
    factor p r n*((1+r)*‖(path p r n 0).x‖) < ‖(path p r n n).g‖ := by
  have hk : 0 < A p r n := zero_lt_one.trans_le (A_one hp hh.le n)
  have hn : 0 ≤ A p r n - (1+r)/2 := by linarith only [A_one hp hh.le n,hr]
  rw [hwin]
  simp only [path,outer,Nat.sub_zero,Nat.sub_self,A_zero,pow_zero,mul_one,Real.norm_eq_abs]
  rw [abs_of_nonneg hn]
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [inv_mul_lt_iff₀ hk]
  have e : (1-p)*p^n*A p r n = 1+r-(p+r)*p^n := by
    have b := pay_prod hp n
    rw [S_geom hp] at b
    unfold A
    linarith only [congrArg (fun a => (1+r)*a) b]
  linarith only [congrArg (fun a => (1+r)*a) e,mul_pos (mul_pos hh hb) (pow_pos hp n)]

/-- A counterexample exactly to deleting the terminal-to-minimizer test.
The hypothesis identifies the active branch by its exact rate. -/
theorem deletion (hp : 0 < p) (hp1 : p ≤ 1) (hb : 0 < p+r) (hr : r ≤ 1)
    (hwin : factor p r n = (A p r n)⁻¹) :
    ∃ Z : ℕ → Jet ℝ, Walk Z n ∧ Feasible p r Z n ∧
      (∀ i ≤ n, slack p r origin (Z i) = 0) ∧
      (∀ i < n, 0 < slack p r (Z i) origin) ∧
      slack p r (Z n) origin < 0 ∧
      factor p r n*((1+r)*‖(Z 0).x‖) < ‖(Z n).g‖ := by
  have hh : 0 < 1+r := by linarith only [hb,hp1]
  refine ⟨path p r n,follows hp r n,?_,?_,?_,?_,excess hp hb hr hh hwin⟩
  · intro i _ j _
    unfold path
    exact (contacts _ _ _ _).1.ge
  · intro i _
    unfold path
    exact (contacts _ _ _ 0).2.1
  · intro i hi
    unfold path
    rw [(contacts p r _ 0).2.2]
    exact mul_pos (by positivity) (sub_pos.mpr (positive hp hp1 hh hi))
  · unfold path
    rw [(contacts p r _ 0).2.2,Nat.sub_self,A_zero]
    exact mul_neg_of_pos_of_neg (by positivity)
      (by linarith only [mul_pos hh (pow_pos hp n)])

end CheckGD.Direction
