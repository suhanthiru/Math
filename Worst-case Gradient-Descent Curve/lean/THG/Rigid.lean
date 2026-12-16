import THG.Tight

/-! Joint equality and the pure modes on the open branches. -/
noncomputable section
set_option maxHeartbeats 3000000
open scoped RealInnerProductSpace
namespace THG

theorem Balanced.cross {p r : ℝ} {n : ℕ} (h : Balanced p r n) :
    prog p r n = |r|^n := by
  rw [prog_eq h.p0,h.eqn,t,inv_pow,inv_inv,abs_of_pos h.r0]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rigidity in unit-step coordinates. Positive initial distance excludes
the stationary zero trajectory. -/
theorem unit_rigidity {p r : ℝ} {n : ℕ} (hn : 0 < n) (hp : p ≤ 1)
    (hb : 0 < p+r) (hr : r < 1)
    {f : E → ℝ} {G : E → E} (hf : Models p r f G) (f0 : f 0 = 0) (g0 : G 0 = 0)
    (x : ℕ → E) (step : ∀ i, x (i+1) = x i-G (x i))
    (xpos : 0 < ‖x 0‖)
    (att : ‖G (x n)‖ = rate p r n*((1+r)*‖x 0‖)) :
    (1+r) • x n = G (x n) ∧
    ∃ u v : E, ⟪u,v⟫ = 0 ∧ (∀ i ≤ n, G (x i) = p^i • u + (-r)^i • v) ∧
      (|r|^n < prog p r n → v = 0) ∧ (prog p r n < |r|^n → u = 0) := by
  have hr0 : 0 < 1+r := by linarith
  have qi := interp hf hb
  have low := qi (x n) 0
  rw [f0,g0] at low
  have star : ∀ i, 0 ≤ I p r 0 (x i) 0 (G (x i)) 0 (f (x i)) := by
    intro i
    simpa only [f0,g0] using qi 0 (x i)
  obtain ⟨gf,gx⟩ := terminal hp hb hr0 low (star n)
  have vpos := mul_pos hr0 xpos
  rcases select hn hp hb hr with ⟨R,h,hR⟩ | ⟨P,h,hP⟩
  · have hq := interp (models_relax hf le_rfl hR) h.b0
    have hist := h.inequality (x := x) (g := fun i => G (x i)) (f := fun i => f (x i))
      step (fun i j => hq (x i) (x j))
    have dec : ∀ i, ‖G (x (i+1))‖^2 ≤ p^2*‖G (x i)‖^2 := by
      intro i
      have e1 := qi (x i) (x (i+1))
      have e2 := qi (x (i+1)) (x i)
      rw [step i] at e1 e2 ⊢
      exact contraction h.p0 hb (hR.trans h.rp.le) e1 e2
    have H := transfer h hb hR dec hist
    have left := joint h.p0 hb hr0 (x := x) (g := fun i => G (x i))
      (f := fun i => f (x i)) step star H gf gx
    have ratio : (a p r n)⁻¹ ≤ rate p r n := by
      rw [← prog_eq h.p0]
      exact le_max_left _ _
    have exactL := le_antisymm left
      ((mul_le_mul_of_nonneg_right ratio vpos.le).trans att.ge)
    have win : |r|^n ≤ prog p r n := by
      have win0 := le_of_mul_le_mul_right (att.ge.trans left) vpos
      rw [← prog_eq h.p0] at win0
      exact le_trans (le_max_right _ _) win0
    obtain ⟨he,hx⟩ := joint_tight h.p0 hb hr0 (x := x) (g := fun i => G (x i))
      (f := fun i => f (x i)) step star H gf gx exactL
    have hz := transfer_tight h hb hR dec hist he
    have sat := h.saturated (x := x) (g := fun i => G (x i)) (f := fun i => f (x i))
      step (fun i j => hq (x i) (x j)) hz
    have tight := fun i j hi hj =>
      upper_tight h.b0 hR (qi (x i) (x j)) (sat i j hi hj)
    obtain ⟨orth,rep⟩ := modes hn hb (x := x) (g := fun i => G (x i))
      (f := fun i => f (x i)) step (fun i j hi hj => (tight i j hi hj).1)
    refine ⟨terminal_tight hp hb hr0 low (star n) hx,_,_,orth,rep,?_,?_⟩
    · intro strict
      have lt : r < R := hR.lt_of_ne (by
        intro er
        subst R
        exact strict.ne' h.cross)
      have u0 := (tight 0 1 (by omega) hn).2 lt
      rw [show x 1 = x 0-G (x 0) from step 0,step_U] at u0
      simp only [fast,show x 1 = x 0-G (x 0) from step 0,u0,smul_zero]
    · intro strict
      exact False.elim (strict.not_ge win)
  · have hq := interp (models_relax hf hP le_rfl) h.b0
    have hist := h.inequality (x := x) (g := fun i => G (x i)) (f := fun i => f (x i))
      step (fun i j => hq (x i) (x j))
    have star' : ∀ i, 0 ≤ I P r 0 (x i) 0 (G (x i)) 0 (f (x i)) := by
      intro i
      simpa only [f0,g0] using hq 0 (x i)
    have right := joint h.p0 h.b0 hr0 (x := x) (g := fun i => G (x i))
      (f := fun i => f (x i)) step star' hist gf gx
    have exactR := le_antisymm right
      ((mul_le_mul_of_nonneg_right h.rate_right vpos.le).trans att.ge)
    have win : prog p r n ≤ |r|^n := by
      have win0 := le_of_mul_le_mul_right (att.ge.trans right) vpos
      rw [h.eqn,t,inv_pow,inv_inv] at win0
      rw [abs_of_pos h.r0]
      exact le_trans (le_max_left _ _) win0
    obtain ⟨he,hx⟩ := joint_tight h.p0 h.b0 hr0 (x := x) (g := fun i => G (x i))
      (f := fun i => f (x i)) step star' hist gf gx exactR
    have sat := h.saturated (x := x) (g := fun i => G (x i)) (f := fun i => f (x i))
      step (fun i j => hq (x i) (x j)) he
    have tight := fun i j hi hj =>
      lower_tight h.b0 hP (qi (x i) (x j)) (sat i j hi hj)
    obtain ⟨orth,rep⟩ := modes hn hb (x := x) (g := fun i => G (x i))
      (f := fun i => f (x i)) step (fun i j hi hj => (tight i j hi hj).1)
    refine ⟨terminal_tight hp hb hr0 low (star n) hx,_,_,orth,rep,?_,?_⟩
    · intro strict
      exact False.elim (strict.not_ge win)
    · intro strict
      have lt : p < P := hP.lt_of_ne (by
        intro er
        subst P
        exact strict.ne h.cross)
      have v0 := (tight 0 1 (by omega) hn).2 lt
      rw [show x 1 = x 0-G (x 0) from step 0,step_V] at v0
      simp only [slow,show x 1 = x 0-G (x 0) from step 0,v0,smul_zero]

end THG
