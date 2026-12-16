import AuditEquiv
import THG.Textbook

/-!
The connection to the submitted result. Only THG.textbook is used from
the submission. Its inputs and conclusion are ordinary mathlib predicates.
-/
noncomputable section
open scoped RealInnerProductSpace Gradient
namespace Referee

theorem sharp_checked : Sharp := by
  intro d N hd hN μ L h R hμ hμL hh hh2 hR
  have hL := lt_of_le_of_lt hμ hμL
  haveI : NeZero d := ⟨hd.ne'⟩
  rw [same_values hμ hL,answer_forms]
  exact THG.textbook (Space d) hμ hμL.le hL hh hh2 hR hN

/-- Derive the original upper bound with explicit GM updates. -/
theorem original_checked : Conjecture3 := by
  intro d N hN μ L h R hμ hμL hh hh2 hR D f s X hf hs step
  have hL := lt_of_le_of_lt hμ hμL
  by_cases hd : 0 < d
  · have sharp := sharp_checked d N hd hN μ L h R hμ hμL hh hh2 hR
    apply sharp.2
    obtain ⟨st,hmin,hx⟩ := hs
    obtain ⟨hu,hf',hc,_,_⟩ := hf.standard hL st hmin
    refine ⟨D,f,s,X,fun i => ∇ f (X i),hf,⟨st,hmin,hx⟩,?_,step,rfl⟩
    intro i _
    rw [hu]
    exact from_gradient hf' (strongConvexOn_zero.mp (hc.mono hμ)) _
  · have hz : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    have hzero : ∇ f (X N) = 0 := Subsingleton.elim _ _
    rw [hzero,norm_zero]
    unfold answer
    apply mul_nonneg (mul_nonneg hL.le hR)
    exact (pow_nonneg (abs_nonneg (1-h)) N).trans (le_max_right _ _)

/-- Literal factor, without the two continuous extensions. -/
theorem printed {d N : ℕ} (hN : 0 < N) {μ L h R : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hh : 0 ≤ h) (hh2 : h ≤ 2) (hR : 0 ≤ R)
    (hp : 1-(μ/L)*h ≠ 0)
    {D : Set (Space d)} {f : Space d → ℝ} {s : Space d} {X : ℕ → Space d}
    (hf : Class D f μ L) (hs : Start D f s (X 0) R)
    (step : ∀ i < N, X (i+1) = X i - (h/L) • ∇ f (X i)) :
    ‖∇ f (X N)‖ ≤ L * R *
      max ((μ/L)/((μ/L-1)+(1-(μ/L)*h)^(-(N:ℤ)))) (|1-h|^N) := by
  have hk := div_pos hμ (hμ.trans hμL)
  simpa only [answer,if_neg hk.ne',if_neg hp] using
    original_checked d N hN μ L h R hμ.le hμL hh hh2 hR D f s X hf hs step

#print axioms Referee.Class.covers
#print axioms Referee.Class.actual
#print axioms Referee.same_values
#print axioms Referee.denominator
#print axioms Referee.sharp_checked
#print axioms Referee.original_checked
#print axioms Referee.printed

end Referee
