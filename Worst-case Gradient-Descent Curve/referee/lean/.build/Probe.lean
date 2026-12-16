import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp
open scoped RealInnerProductSpace Gradient Topology NNReal
open Filter Asymptotics InnerProductSpace
#check norm_add_sq_real
#check norm_sub_sq_real
#check real_inner_smul_left
#check real_inner_smul_right
#check inner_smul_right
#check norm_sub_le
#check dist_le_norm_add_norm
#check norm_sub_rev
#check norm_sub_le_iff
#check le_of_sq_le_sq
#check LipschitzWith.of_dist_le_mul
#check lipschitzWith_iff_dist_le_mul
#check lipschitzWith_iff_norm_sub_le
#check LipschitzWith.continuous
#check IsCompact.inter_right
#check IsCompact.inter_left
#check IsCompact.prod
#check isCompact_closedBall
#check Metric.mem_closedBall
#check Metric.mem_closedBall_self
#check IsCompact.exists_isMinOn
#check IsMinOn
#check HasDerivAt.tendsto_slope_zero_right
#check HasGradientAt.gradient
#check StrongConvexOn.mono
#check strongConvexOn_zero
#check strongConvexOn_iff_convex
#check ConvexOn.2
#check isClosed_le
#check zpow_neg
#check zpow_natCast
#check inv_pow
#check hasGradientAt_iff_isLittleO
#check FiniteDimensional.proper_real
#check isLittleO_iff
#check EuclideanSpace.norm_eq
#check Function.iterate_succ_apply'
example (d : ℕ) [NeZero d] : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
example (d : ℕ) : CompleteSpace (EuclideanSpace ℝ (Fin d)) := inferInstance
example (d : ℕ) : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)) := inferInstance
