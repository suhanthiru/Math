import FiniteEstimate
import Sample

/-! This file uses neither the prescribed-point construction nor any
attainment theorem. Only the earlier independently stated target is needed. -/
noncomputable section
set_option maxHeartbeats 2500000
open scoped RealInnerProductSpace Gradient
open Referee
namespace CheckGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ L h R : ℝ} {n : ℕ} {f : E → ℝ} {s : E} {X : ℕ → E}

/-- Direct estimate for the given sequence, including a zero-dimensional space. -/
theorem physical (hμ : 0 ≤ μ) (hm : μ < L) (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hd : Differentiable ℝ f) (hs : StrongConvexOn Set.univ μ f)
    (hl : ∀ x y, ‖∇ f x-∇ f y‖ ≤ L*‖x-y‖) (hmin : ∀ y, f s ≤ f y)
    (hx : ‖X 0-s‖ ≤ R) (step : ∀ i < n, X (i+1) = X i-(h/L) • ∇ f (X i)) :
    ‖∇ f (X n)‖ ≤ polynomial μ L h R n := by
  have hL := hμ.trans_lt hm
  have initial : ‖∇ f (X 0)‖ ≤ L*R := by
    have e := hl (X 0) s
    rw [at_zero hd hmin,sub_zero] at e
    exact e.trans (mul_le_mul_of_nonneg_left hx hL.le)
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    simpa [polynomial] using initial
  rcases hh.eq_or_lt with hh|hh
  · subst h
    have const (i : ℕ) (hi : i ≤ n) : X i = X 0 := by
      induction i with
      | zero => rfl
      | succ k ih =>
        rw [step k hi,zero_div,zero_smul,sub_zero]
        exact ih ((Nat.le_succ k).trans hi)
    rw [const n le_rfl]
    simpa [polynomial] using initial
  let p := 1-μ/L*h
  let r := h-1
  have hb : 0 < p+r := by
    have k : μ/L < 1 := (div_lt_one hL).mpr hm
    unfold p r
    linarith only [mul_lt_mul_of_pos_right k hh]
  have hp : p ≤ 1 := sub_le_self _ (mul_nonneg (div_nonneg hμ hL.le) hh.le)
  have hr : r ≤ 1 := by unfold r; linarith only [hh2]
  let Z := fun i => sample f s (h/L) (X i)
  have interp := scaling_exact (h := h) hμ hm hd hs hl s
  have ok : Feasible p r Z n := fun i _ j _ => interp (X i) (X j)
  have from0 (i : ℕ) (_ : i ≤ n) : 0 ≤ slack p r origin (Z i) := by
    simpa only [origin_eq hd hmin] using interp s (X i)
  have toN : 0 ≤ slack p r (Z n) origin := by
    simpa only [origin_eq hd hmin] using interp (X n) s
  have bound := finite_bound hn hb hp hr (generates step) ok from0 toN
  have scale := div_pos hh hL
  change ‖(h/L) • ∇ f (X n)‖ ≤ factor p r n * ((1+r)*‖X 0-s‖) at bound
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos scale,show 1+r=h by unfold r; ring] at bound
  have hf : 0 ≤ factor p r n :=
    (pow_nonneg (abs_nonneg r) n).trans (le_max_right _ _)
  have exact_scale : factor p r n * (h*R) = h/L*polynomial μ L h R n := by
    have e : polynomial μ L h R n = L*R*factor p r n := by
      unfold polynomial factor p r
      dsimp only
      rw [show 1+(h-1)=h by ring,show 1-h= -(h-1) by ring,abs_neg]
    rw [e]
    rw [← mul_assoc (h/L) (L*R),← mul_assoc (h/L) L R,div_mul_cancel₀ _ hL.ne']
    ring
  apply le_of_mul_le_mul_left _ scale
  rw [← exact_scale]
  exact bound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hh.le) hf)

/-- The original epigraph statement with the two limiting conventions. -/
theorem all_runs : Referee.Source.Claim := by
  intro d n μ L h R hμ hm _ hh hh2 F s hf hmin
  have hL := hμ.trans_lt hm
  obtain ⟨h1,h2⟩ := Source.at_minimum hf hmin
  obtain ⟨full,hd,hs,hl,h0⟩ := (Source.class_iff.mp hf).standard hL h1 h2
  have eq (x) : F x = (↑(Source.value F x) : WithTop ℝ) :=
    Source.real_value (by rw [full]; exact Set.mem_univ x)
  refine ⟨Source.value F,eq,hd,?_⟩
  intro X hx step
  rw [Source.rhs_eq n hL hμ hm.le hh hh2]
  exact physical hμ hm hh hh2 hd hs hl h0 hx step

end CheckGD
