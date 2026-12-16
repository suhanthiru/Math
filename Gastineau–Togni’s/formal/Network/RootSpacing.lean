import Network.Spacing

/-! A mark can be switched twice to create a new link at a center two
steps away. The proof works in every minimum coloring. -/
namespace Network.Net.Family
open Hue
variable {V E C : Type} {G : Net V E} {S : G.State C}
    {A : Family S} {k l : C} {x p d w r : V}

/-- A position two steps from a mark cannot share a center with a
position two steps from any mark or link. -/
theorem Mark.center_two (h : A.Mark k x) (xp : (A.ring k).Apart x p)
    (pw : (A.ring k).Arm p w) (dw : (A.ring l).Arm d w) (pd : p ≠ d)
    (far : (A.ring l).Apart d r) :
    ¬ A.Mark l r ∧ ∀ n, ¬ A.Direct l r n := by
  have types := complete (A.diff_type pw dw pd)
  have kl := A.diff_cycle pw dw pd
  obtain ⟨ne,y,xy,yp⟩ := xp
  obtain ⟨T,B,t,b,fix,_⟩ := h.turn xy types.2.1
  have second : B.hue k ≠ A.hue l := by rw [t.hue]; exact types.2.2.symm
  obtain ⟨U,D,u,_,keep,_⟩ := b.turn t.side second
  have stable : ∀ i, i ≠ k → A.Stable D i := by
    intro i diff
    exact ⟨(keep i diff).1.trans (fix i diff).1,(keep i diff).2.trans (fix i diff).2⟩
  have onP := (u.across p (t.bend p ne yp)).onR
  have same := stable l kl.symm
  have old : (D.ring l).Arm d w := by rw [same.1]; exact dw
  have hit : (D.ring k).On w := by
    obtain ⟨e,j⟩ := pw.adj
    by_cases c : (D.ring k).Has e
    · exact (D.ring k).has_on c j.right
    have arm : (D.ring k).Arm p w := ⟨onP,e,j,c⟩
    exact False.elim (D.diff_type arm old pd (u.hue.trans same.2.symm))
  have link : D.Direct l d k := ⟨kl.symm,w,old,hit⟩
  have apart : (D.ring l).Apart d r := by rw [same.1]; exact far
  constructor
  · rintro ⟨z,a,leaf⟩
    have m : D.Mark l r := ⟨z,by rw [same.1]; exact a,leaf⟩
    exact m.two_direct apart.rev link
  · intro n direct
    have nk : n ≠ k := fun eq => types.1 ((congrArg A.hue eq.symm).trans direct.hue.symm)
    obtain ⟨ln,z,a,v⟩ := direct
    have m : D.Direct l r n := ⟨ln,z,by rw [same.1]; exact a,
      by rw [(stable n nk).1]; exact v⟩
    exact nk (m.same_two apart.rev link)

#print axioms Mark.center_two
end Network.Net.Family
