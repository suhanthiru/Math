import DirectUpper
import AuditRays
import DirectedTests

/-! The upper proof and radial construction meet only here. -/
noncomputable section
set_option maxHeartbeats 1200000
open scoped RealInnerProductSpace Gradient
open Referee

namespace CheckGD

/-- Fix both points. Dimension zero is allowed since the radius on the
right is the actual distance and therefore vanishes in that case. -/
theorem prescribed {d : ℕ} (s x : Space d) {μ L h : ℝ}
    (hμ : 0 ≤ μ) (hm : μ < L) (hh : 0 ≤ h) (hh2 : h ≤ 2) (N : ℕ) :
    IsGreatest (Radial.AtPair s x μ L h N) (Source.rhs μ L h ‖x-s‖ N) :=
  Radial.from_upper all_runs s x hμ hm hh hh2 N

/-- The attainable maximum at every radius, in every positive dimension.
The minimizer and the initial point can be prescribed at distance R. -/
theorem attained : Referee.Source.Tight := by
  intro d N hd μ L h R hμ hm hR hh hh2
  have hL := hμ.trans_lt hm
  constructor
  · haveI : NeZero d := ⟨hd.ne'⟩
    obtain ⟨v,hv⟩ := exists_ne (0 : Space d)
    let x := (R/‖v‖) • v
    have hn := norm_pos_iff.mpr hv
    have radius : ‖x-0‖ = R := by
      unfold x
      rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hR hn.le),
        div_mul_cancel₀ _ hn.ne']
    have hit := Radial.attains (0:Space d) x hm.le hμ hL hh hh2 N
    rw [radius] at hit
    obtain ⟨F,f,X,hf,hmin,he,hdiff,hx,hs,hg⟩ := hit
    exact ⟨F,0,f,X,hf,hmin,he,hdiff,by rw [hx,radius],hs,hg⟩
  · rintro _ ⟨F,s,f,X,hf,hmin,he,_,hx,hstep,rfl⟩
    obtain ⟨u,eq,_,ub⟩ := all_runs d N μ L h R hμ hm hR hh hh2 F s hf hmin
    have ident : u = f := funext fun y => WithTop.coe_injective ((eq y).symm.trans (he y))
    rw [ident] at ub
    exact ub X hx hstep

#print axioms CheckGD.cycle
#print axioms CheckGD.Direction.deletion
#print axioms CheckGD.all_runs
#print axioms Referee.Radial.exhibits
#print axioms CheckGD.prescribed
#print axioms CheckGD.attained

end CheckGD
