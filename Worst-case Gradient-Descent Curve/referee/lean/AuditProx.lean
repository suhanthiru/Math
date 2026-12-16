import AuditDomain
import THG.Moreau

/-! Remove the supplied-map assumption in finite dimensions. As in THG.Moreau,
ψ denotes the penalty already multiplied by λ and β the modulus λδ. -/
noncomputable section
open THG
open scoped RealInnerProductSpace
set_option maxHeartbeats 1800000
namespace Referee
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {ψ : E → ℝ} {β : ℝ} {s : E}

theorem strong_chord (hc : StrongConvexOn D β ψ) : StrongOn β D ψ := by
  intro x hx y hy t ht ht'
  have hl := sub_nonneg.mpr ht'
  have hs : 1-t+t=1 := by ring
  have c := hc.2 hx hy hl ht hs
  change ψ ((1-t) • x + t • y) ≤
    (1-t)*ψ x+t*ψ y-(1-t)*t*(β/2*‖x-y‖^2) at c
  rw [show x+t • (y-x)=(1-t) • x+t • y by module,norm_sub_rev y x]
  exact ⟨hc.1 hx hy hl ht hs,by linarith only [c]⟩

theorem prox_unique (hb : 0 ≤ β) (hc : StrongConvexOn D β ψ)
    {P Q : E → E} (hP : Prox D ψ P) (hQ : Prox D ψ Q) : P = Q := by
  funext x
  have a := prox_model hb (strong_chord hc) hP x (hQ x).1
  have b := (hQ x).2 (P x) (hP x).1
  have h : ‖Q x-x‖^2 = ‖P x-x‖^2 + ‖Q x-P x‖^2 - 2*⟪x-P x,Q x-P x⟫ := by
    rw [show Q x-x = Q x-P x-(x-P x) by module,norm_sub_sq_real,
       norm_sub_rev (P x) x,real_inner_comm]
    ring
  have eq : ‖Q x-P x‖^2 = 0 := le_antisymm
    (by linarith only [a,b,h,mul_nonneg hb (sq_nonneg ‖Q x-P x‖)]) (sq_nonneg _)
  exact (sub_eq_zero.mp (by simpa using eq : Q x - P x = 0)).symm

variable [FiniteDimensional ℝ E]

theorem prox_exists (hb : 0 ≤ β) (hc : StrongConvexOn D β ψ)
    (he : IsClosed {z : E × ℝ | z.1 ∈ D ∧ ψ z.1 ≤ z.2})
    (hs : s ∈ D) (hm : ∀ u ∈ D, ψ s ≤ ψ u) : ∃! P, Prox D ψ P := by
  choose P hP hmin using fun y => regularize he hs hm y (by norm_num : (0:ℝ) < 1)
  have hp : Prox D ψ P := by
    intro y
    refine ⟨hP y,?_⟩
    intro u hu
    linarith only [hmin y u hu]
  exact ⟨P,hp,fun _ hQ => prox_unique hb hc hQ hp⟩

theorem prox_bound (hb : 0 ≤ β) (hc : StrongConvexOn D β ψ)
    (he : IsClosed {z : E × ℝ | z.1 ∈ D ∧ ψ z.1 ≤ z.2})
    (hs : s ∈ D) (hm : ∀ u ∈ D, ψ s ≤ ψ u)
    {h R : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 2)
    {x : E} (hx : ‖x-s‖ ≤ R) (n : ℕ) :
    ∃! P, Prox D ψ P ∧
      ‖residual P (run h (residual P) x n)‖ ≤ R*curve n h (β/(1+β)) := by
  obtain ⟨P,hP,unique⟩ := prox_exists hb hc he hs hm
  exact ⟨P,⟨hP,prox_upper hb (strong_chord hc) hP hh hh' hs hm hx n⟩,fun Q hQ => unique Q hQ.1⟩

#print axioms Referee.prox_exists
#print axioms Referee.prox_bound
end Referee
