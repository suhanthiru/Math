import THG.Sharp
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
THG smoothness is Lipschitz continuity of the gradient. If the first
branch wins strictly, no exact maximizer has a differentiable gradient
at its terminal point. This checks the scope of the attainment claim.
-/
noncomputable section
open THG Filter
open scoped RealInnerProductSpace Topology
set_option maxHeartbeats 2700000
namespace Referee.Kink

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {μ L h R : ℝ} {f : E → ℝ} {g : E → E} {s x d : E}

/-- The Lipschitz and strong convexity bounds support the scalar gradient
at the same point by affine functions of distinct slopes. -/
theorem two_contacts (hf : SmoothSC μ L f g) (hμL : μ < L) (hd : d ≠ 0)
    (hs : g s = 0) (h₁ : g (s + d) = L • d)
    {A : ℝ} (hA : 1 < A) (h₂ : g (s + A • d) = (L + μ*(A-1)) • d) :
    ¬ DifferentiableAt ℝ (fun t : ℝ => ⟪g (s + t • d),d⟫) 1 := by
  let m (t : ℝ) := ⟪g (s + t • d),d⟫
  have at_one : m 1 = L*‖d‖^2 := by
    unfold m
    rw [one_smul,h₁,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have at_A : m A = (L+μ*(A-1))*‖d‖^2 := by
    unfold m
    rw [h₂,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have left : IsLocalMax (fun t => m t - t*(L*‖d‖^2)) 1 := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    have e := hf.2.1 (s + t • d) s
    rw [hs,sub_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at e
    have b := (real_inner_le_norm (g (s+t • d)) d).trans
      (mul_le_mul_of_nonneg_right e (norm_nonneg d))
    change m t ≤ _ at b
    linarith only [b,at_one]
  have right : IsLocalMax (fun t => m t - t*(μ*‖d‖^2)) 1 := by
    filter_upwards [gt_mem_nhds hA] with t ht
    have ht' : 0 < A-t := sub_pos.mpr ht
    have l := hf.2.2 (s+A • d) (s+t • d)
    have r := hf.2.2 (s+t • d) (s+A • d)
    have e : (s+A • d) - (s+t • d) = (A-t) • d := by module
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos ht',real_inner_smul_right] at l
    rw [← neg_sub (s+A • d) (s+t • d),e,norm_neg,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht',inner_neg_right,real_inner_smul_right] at r
    have cmp : μ*(A-t)*‖d‖^2 ≤ m A - m t := by
      apply le_of_mul_le_mul_left _ ht'
      unfold m
      linarith only [l,r]
    linarith only [cmp,at_one,at_A]
  intro diff
  change DifferentiableAt ℝ m 1 at diff
  have maxL := left.hasDerivAt_eq_zero
    (diff.hasDerivAt.sub ((hasDerivAt_id' (1:ℝ)).mul_const (L*‖d‖^2)))
  have maxμ := right.hasDerivAt_eq_zero
    (diff.hasDerivAt.sub ((hasDerivAt_id' (1:ℝ)).mul_const (μ*‖d‖^2)))
  linarith only [maxL,maxμ,mul_lt_mul_of_pos_right hμL (pow_pos (norm_pos_iff.mpr hd) 2)]

theorem strict {n : ℕ} (hf : SmoothSC μ L f g)
    (hμ : 0 ≤ μ) (hμL : μ < L) (hL : 0 < L) (hh : 0 < h) (hh2 : h < 2)
    (hR : 0 < R) (hn : 0 < n) (hmin : ∀ y, f s ≤ f y) (hx : ‖x-s‖ ≤ R)
    (win : |h-1|^n < prog (1-μ/L*h) (h-1) n)
    (hdiff : DifferentiableAt ℝ g (run (h/L) g x n)) :
    ‖g (run (h/L) g x n)‖ < L*R*curve n h (μ/L) := by
  refine (gradient_upper hf hμ hμL.le hL hh.le hh2.le hmin hx n).lt_of_ne ?_
  intro att
  obtain ⟨_,terminal,u,v,_,rep,slow,_⟩ :=
    gradient_rigidity hf hμ hμL hL hh hh2 hR hn hmin hx att
  have hv := slow win
  let p := 1-μ/L*h
  have hp : 0 < p := by
    by_contra! hz
    have k : μ/L < 1 := (div_lt_one hL).mpr hμL
    have b : 0 ≤ p+(h-1) := by unfold p; nlinarith
    exact win.not_ge (prog_le_osc hz b (by linarith) n)
  have cg : 0 < curve n h (μ/L) :=
    lt_of_lt_of_le ((pow_nonneg (abs_nonneg _) n).trans_lt win) (le_max_left _ _)
  have pos : 0 < ‖g (run (h/L) g x n)‖ := by
    rw [att]
    exact mul_pos (mul_pos hL hR) cg
  cases n with
  | zero => omega
  | succ k =>
    let y := run (h/L) g x k
    let z := run (h/L) g x (k+1)
    let d := z-s
    have hterm : g z = L • d := terminal.symm
    have d0 : d ≠ 0 := by
      intro ez
      change 0 < ‖g z‖ at pos
      rw [hterm,ez,smul_zero,norm_zero] at pos
      exact lt_irrefl _ pos
    have ez : s + d = z := by unfold d; module
    have onestep : p • g y = g z := by
      unfold y z p
      rw [rep k (by omega),rep (k+1) le_rfl,hv,smul_zero,smul_zero,add_zero,add_zero,
        smul_smul,pow_succ']
    have prev : g y = (L/p) • d := by
      have e := congrArg (fun w : E => p⁻¹ • w) onestep
      change p⁻¹ • p • g y = p⁻¹ • g z at e
      rw [hterm,inv_smul_smul₀ hp.ne',smul_smul,inv_mul_eq_div] at e
      exact e
    let A := 1+h/p
    have hA : 1 < A := lt_add_of_pos_right _ (div_pos hh hp)
    have whereY : s + A • d = y := by
      have e : z = y - (h/L) • g y := rfl
      rw [prev,smul_smul,show h/L*(L/p) = h/p by field_simp] at e
      unfold A
      rw [add_smul,one_smul,← add_assoc,ez,e,sub_add_cancel]
    have wh : g (s+A • d) = (L+μ*(A-1)) • d := by
      have ra : L/p = L+μ*(A-1) := by
        unfold A
        rw [add_sub_cancel_left]
        field_simp
        unfold p
        field_simp
        ring
      rw [whereY,prev,ra]
    have nd := two_contacts hf hμL d0 (stationary hf.curv hL hmin)
      (by rw [ez,hterm]) hA wh
    apply nd
    let line := fun t : ℝ => s+t • d
    have dz : line 1 = z := by unfold line; rw [one_smul,ez]
    have dl : DifferentiableAt ℝ line 1 :=
      (((hasDerivAt_id' (1:ℝ)).smul_const d).const_add s).differentiableAt
    change DifferentiableAt ℝ g z at hdiff
    rw [← dz] at hdiff
    have vv := (InnerProductSpace.toDual ℝ E d).differentiableAt.comp 1
      (hdiff.comp 1 dl)
    simpa only [Function.comp_def,InnerProductSpace.toDual_apply,
      real_inner_comm d,line] using vv

omit [CompleteSpace E] in
/-- Terminal perturbation estimate used with the smoothed gradient.
The two analytic checks needed here are nonexpansion for g and a uniform
bound on the perturbation. No derivatives of the perturbation are assumed. -/
theorem perturbation {b : E → E} {η : ℝ} (hL : 0 < L) (hh : 0 ≤ h)
    (lip : ∀ x y, ‖g x-g y‖ ≤ L*‖x-y‖)
    (ne : ∀ x y, ‖(x-(h/L) • g x) - (y-(h/L) • g y)‖ ≤ ‖x-y‖)
    (flat : ∀ x, ‖g x-b x‖ ≤ η) (x : E) (n : ℕ) :
    ‖g (run (h/L) g x n) - b (run (h/L) b x n)‖ ≤ (1+n*h)*η := by
  have tri (a b c : E) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  let X := run (h/L) g x
  let Y := run (h/L) b x
  have hs : 0 ≤ h/L := div_nonneg hh hL.le
  have dist (i : ℕ) : ‖X i-Y i‖ ≤ i*(h/L)*η := by
    induction i with
    | zero => simp [X,Y,run]
    | succ j ih =>
      let z := Y j - (h/L) • g (Y j)
      have e : z-Y (j+1) = -(h/L) • (g (Y j)-b (Y j)) := by
        change Y j - (h/L) • g (Y j) - (Y j - (h/L) • b (Y j)) = _
        module
      have locald := tri (X (j+1)) z (Y (j+1))
      rw [e,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hs] at locald
      have bnd : ‖X (j+1)-z‖ ≤ ‖X j-Y j‖ := ne (X j) (Y j)
      rw [Nat.cast_succ]
      linarith only [locald,bnd,ih,mul_le_mul_of_nonneg_left (flat (Y j)) hs]
  have orig := (lip (X n) (Y n)).trans (mul_le_mul_of_nonneg_left (dist n) hL.le)
  rw [show L*(n*(h/L)*η) = n*h*η by field_simp] at orig
  change ‖g (X n) - b (Y n)‖ ≤ _
  linarith only [orig,flat (Y n),tri (g (X n)) (g (Y n)) (b (Y n))]

#print axioms Referee.Kink.perturbation
#print axioms Referee.Kink.two_contacts
#print axioms Referee.Kink.strict
end Referee.Kink
