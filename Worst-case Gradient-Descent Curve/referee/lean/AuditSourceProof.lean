import AuditSource
import AuditFull

/-! Proofs of the formulation with actual values in WithTop ℝ. -/
noncomputable section
open scoped RealInnerProductSpace Gradient
namespace Referee.Source

theorem tight_checked : Tight := by
  intro d N hd μ L h R hμ hμL hR hh hh2
  have hL := lt_of_le_of_lt hμ hμL
  rw [same_outcomes hμ hL,rhs_eq N hL hμ hμL.le hh hh2 R]
  exact all_checked d N hd μ L h R hL hμ hμL.le hh hh2 hR

theorem claim_checked : Claim := by
  intro d N μ L h R hμ hμL hR hh hh2 F s hf hm
  have hL := lt_of_le_of_lt hμ hμL
  obtain ⟨he,hd⟩ := finite hL hf hm
  refine ⟨value F,he,hd,?_⟩
  intro X hstart hstep
  rcases Nat.eq_zero_or_pos d with hz|hdim
  · subst d
    have hz' : ∇ (value F) (X N) = 0 := Subsingleton.elim _ _
    rw [hz',norm_zero]
    unfold rhs
    apply mul_nonneg (mul_nonneg hL.le hR)
    exact (pow_nonneg (abs_nonneg (1-h)) N).trans (le_max_right _ _)
  · exact (tight_checked d N hdim μ L h R hμ hμL hR hh hh2).2
      ⟨F,s,value F,X,hf,hm,he,hd,hstart,hstep,rfl⟩

#print axioms Referee.Source.class_iff
#print axioms Referee.Source.subgradient_iff
#print axioms Referee.Source.finite
#print axioms Referee.Source.lift_iff
#print axioms Referee.Source.same_outcomes
#print axioms Referee.Source.rhs_eq
#print axioms Referee.Source.tight_checked
#print axioms Referee.Source.claim_checked

end Referee.Source
