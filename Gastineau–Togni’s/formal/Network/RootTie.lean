import Network.Restricted

/-! An ordinary interchange at a center brings the specified vertex
onto a cycle without changing any reserved color or the rank sum. -/
namespace Network.Net.Family
open Hue
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S}
    {H : Catalog C} {x g y : V} {e : E} {b : Hue} {k l : C}

def Settled (A : Family S) (x : V) :=
  (∃ k, (A.ring k).On x ∧ A.hue k = Z) ∨
  (A.Outside x ∧ ∀ k g y l, (A.ring k).Arm g x → (A.ring k).Side g y → ¬ A.Shared k y l)


theorem settle (H : Catalog C) (h : G.Pendant x e) (S : G.State C)
    (leafColor : S.f e = some Z) :
    ∃ (T : G.State C) (B : Family T), B.High ∧ G.Pinned S.f T.f ∧ B.Settled x := by
  obtain ⟨T,B,opt,pin⟩ := leading H S
  obtain ⟨z,j,lz⟩ := h.tip
  have col := (pin j.right lz).trans leafColor
  by_cases ox : B.Outside x
  · by_cases bad : ∃ k g y l, (B.ring k).Arm g x ∧ (B.ring k).Side g y ∧ B.Shared k y l
    · obtain ⟨k,g,y,l,arm,s,p⟩ := bad
      have r : B.Restricted x e Z k g := ⟨h,ox,col,arm⟩
      have low := r.offer s p.offer p.hue
      obtain ⟨U,D,t,a,keep,fix⟩ := p.turn s.rev
      have best := opt.exchange keep.pin p.diff t.hue a (fun _ u v => (fix _ u v).2)
      exact ⟨U,D,best.high,pin.trans keep.pin,
        .inl ⟨k,(t.across _ arm).onR,t.hue.trans low.symm⟩⟩
    exact ⟨T,B,opt.high,pin,.inr ⟨ox,fun i p q m a s t => bad ⟨i,p,q,m,a,s,t⟩⟩⟩
  have existsRing : ∃ i, (B.ring i).On x :=
    Classical.byContradiction fun bad => ox (fun i oi => bad ⟨i,oi⟩)
  obtain ⟨i,oi⟩ := existsRing
  obtain ⟨_,r,arm,_⟩ := h.arm oi
  have hz : B.hue i = Z := by
    have t := arm.hue (B.runs i) r
    exact Option.some.inj (t.symm.trans col)
  exact ⟨T,B,opt.high,pin,.inl ⟨i,oi,hz⟩⟩

#print axioms settle
end Network.Net.Family
