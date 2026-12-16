import AuditRate
import AuditSolution

/-! A separate all-horizon endpoint check of the note's Theorem 1. -/
noncomputable section
namespace Referee

theorem all_checked : AllCases := by
  intro d N hd μ L h R hL hμ hμL hh hh' hR
  haveI : NeZero d := ⟨hd.ne'⟩
  rcases Nat.eq_zero_or_pos N with hzero | hn
  · subst N
    rw [zero_iterations hμ hL h R,zero_rate,same_values hμ hL,
      polynomial_matches (by norm_num : 0 < (1:ℕ)) hL hμ hμL le_rfl (by norm_num),
      answer_forms]
    exact THG.textbook (Space d) hμ hμL hL le_rfl (by norm_num) hR (by norm_num)
  · rw [same_values hμ hL,polynomial_matches hn hL hμ hμL hh hh',answer_forms]
    exact THG.textbook (Space d) hμ hμL hL hh hh' hR hn

#print axioms Referee.regular_denominator
#print axioms Referee.polynomial_matches
#print axioms Referee.zero_iterations
#print axioms Referee.all_checked

end Referee
