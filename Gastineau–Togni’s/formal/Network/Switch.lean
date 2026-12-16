import Network.Change

/-! Three ways to carry out a turn, retaining nonparticipating rings. -/
namespace Network.Net

/-- All existing leaf edges retain their colors. Inactive labels do
not count. We orient the equality from the new coloring to the old. -/
def Pinned {V E : Type} (G : Net V E) (f g : Paint E) : Prop :=
  ∀ ⦃v e⦄, G.I v e → G.Leaf v → g e = f e

theorem Pinned.refl {V E : Type} (G : Net V E) (f : Paint E) : G.Pinned f f :=
  fun _ _ _ _ => rfl

theorem Pinned.trans {V E : Type} {G : Net V E} {f g h : Paint E}
    (p : G.Pinned f g) (q : G.Pinned g h) : G.Pinned f h :=
  fun _ _ i l => (q i l).trans (p i l)

theorem Join.middle {V E : Type} {G : Net V E} {x y z : V} {e d : E}
    (j : G.Join x e z) (k : G.Join y d z) (diff : x ≠ y) : ¬G.Leaf z := by
  intro leaf
  obtain rfl := leaf _ _ j.right k.right
  exact diff (k.rev.unique j.rev)

namespace Family

open Hue
variable {V E C : Type} {G : Net V E} {S T U : G.State C}
    {A : Family S} {k l m : C} {x y z u v : V} {a b c : Hue}

theorem Prepared.pinned (p : A.Prepared T) : G.Pinned S.f T.f := by
  intro w e i leaf
  exact p.external e (fun k h => (A.ring k).on_not_leaf ((A.ring k).has_on h i) leaf)

theorem Prepared.pin_change (p : A.Prepared T) {P : V → Prop}
    (cl : G.Closed T.f a b P) (safe : ∀ v, P v → ¬G.Leaf v) :
    G.Pinned S.f (T.change cl).f := by
  intro w e i leaf
  exact (State.change_off cl i (fun h => safe w h leaf)).trans (p.pinned i leaf)

/-- Data used to contract a triangle after changing one of its spokes. -/
structure AtSpoke (A : Family S) (U : G.State C) (k : C) (x y : V) : Prop where
  pin : G.Pinned S.f U.f
  hole : G.Join x (U.hole k) y
  other : ∀ p q e, p ≠ x → (A.ring k).Arm p q → G.Join p e q → U.f e = some (A.hue k)

theorem Mark.turn (h : A.Mark k x) (side : (A.ring k).Side x y) (ne : A.hue k ≠ b) :
    ∃ (U : G.State C) (B : Family U), A.Turn B k x y b ∧ B.Mark k x ∧
      (∀ m, m ≠ k → A.Stable B m) ∧
      ∀ p q e, p ≠ x → (A.ring k).Arm p q → G.Join p e q → U.f e = some (A.hue k) := by
  obtain ⟨z,arm,leaf⟩ := h
  obtain ⟨e,j⟩ := arm.adj
  obtain ⟨T,pt,gap,mx,my,_⟩ := A.initial.at_edge k side (complete ne)
  have old := arm.hue (pt.runs k) j
  have cl := Closed.edge T.proper j old mx (leaf.miss j.right old ne)
  obtain ⟨B,fixed⟩ := pt.changed cl
  have yz : y ≠ z := fun h => side.onR.elim (fun i hi =>
    (A.ring k).on_not_leaf ⟨i,hi.trans h⟩ leaf)
  have turn := pt.turn k (complete ne) gap mx my cl (.inl rfl)
    (fun h => h.elim side.ne.symm yz) B
  refine ⟨_,B,turn,⟨z,turn.arm z arm,leaf⟩,?_,?_⟩
  · intro m hm
    apply fixed
    rintro p hp (rfl | rfl)
    · exact hm (A.owner hp side.onL)
    · exact (A.ring m).on_not_leaf hp leaf
  · intro p q d nx h j'
    have nz : p ≠ z := fun he => h.not_leaf (he.symm ▸ leaf)
    rw [State.change_off cl j'.left (fun h => h.elim nx nz)]
    exact h.hue (pt.runs k) j'

theorem Direct.turn (h : A.Direct k x l) (side : (A.ring k).Side x y) (ne : A.hue k ≠ b) :
    ∃ (U : G.State C) (B : Family U), A.Turn B k x y b ∧ B.Direct k x l ∧
      B.hue l = b ∧ A.AtSpoke U k x y ∧ ∀ m, m ≠ k → m ≠ l → A.Stable B m := by
  have hue := h.hue
  obtain ⟨kl,z,arm,on'⟩ := h
  obtain ⟨e,j⟩ := arm.adj
  obtain ⟨W,pw,g,mx,my,_⟩ := A.initial.at_edge k side (complete ne)
  obtain ⟨T,pt,iz,mz,away⟩ := pw.at_position l on' (show A.hue l ≠ b by rw [←hue]; exact ne)
  have gap : G.Join x (T.hole k) y := by rw [away.hole k kl]; exact g
  have mx' := away.missing kl side.onL mx
  have my' := away.missing kl side.onR my
  have cl := Closed.edge T.proper j (arm.hue (pt.runs k) j) mx' mz
  obtain ⟨B,fixed⟩ := pt.changed cl
  have yz : y ≠ z := fun eq => kl (A.owner side.onR (eq.symm ▸ on'))
  have turn := pt.turn k (complete ne) gap mx' my' cl (.inl rfl)
    (fun h => h.elim side.ne.symm yz) B
  have onB : (B.ring l).On z := (B.ring l).has_on (B.runs l).has iz
  have dB : B.Direct k x l := ⟨kl,z,turn.arm _ arm,onB⟩
  refine ⟨_,B,turn,dB,dB.hue.symm.trans turn.hue,⟨?_,gap,?_⟩,?_⟩
  · apply pt.pin_change
    rintro _ (rfl|rfl)
    · exact arm.not_leaf
    · exact (A.ring l).on_not_leaf on'
  · intro p q d nx a j'
    have nz : p ≠ z := fun eq => kl (A.owner a.1 (eq.symm ▸ on'))
    rw [State.change_off cl j'.left (fun h => h.elim nx nz)]
    exact a.hue (pt.runs k) j'
  intro m mk ml
  apply fixed
  rintro p hp (rfl | rfl)
  · exact mk (A.owner hp side.onL)
  · exact ml (A.owner hp on')

theorem Shared.turn (h : A.Shared k x l) (side : (A.ring k).Side x y) :
    ∃ (U : G.State C) (B : Family U), A.Turn B k x y (A.hue l) ∧
      B.hue l = A.hue k ∧ A.AtSpoke U k x y ∧ ∀ m, m ≠ k → m ≠ l → A.Stable B m := by
  have ne := h.hue
  have kl := h.diff
  obtain ⟨z,u,arm,g,xu⟩ := h
  have oz := A.shared_out arm g xu
  obtain ⟨e,j⟩ := arm.adj
  obtain ⟨d,j'⟩ := g.adj
  obtain ⟨W,pw,gap',mx,my,_⟩ := A.initial.at_edge k side (complete ne)
  obtain ⟨T,pt,iu,mu,away⟩ := pw.at_position l g.1 ne.symm
  have gap : G.Join x (T.hole k) y := by rw [away.hole k kl]; exact gap'
  have mx' := away.missing kl side.onL mx
  have my' := away.missing kl side.onR my
  have cl := Closed.pair T.proper j j'.rev (arm.hue (pt.runs k) j)
    (g.hue (pt.runs l) j') mx' mu
  obtain ⟨B,fixed⟩ := pt.changed cl
  have yz : y ≠ z := fun eq => oz k (eq ▸ side.onR)
  have yu : y ≠ u := fun eq => kl (A.owner side.onR (eq.symm ▸ g.1))
  have turn := pt.turn k (complete ne) gap mx' my' cl (.inl rfl)
    (fun h => h.elim side.ne.symm (fun h' => h'.elim yz yu)) B
  have promote := pt.new_hue l cl B ne (.inr rfl) iu (.inr (.inr rfl)) (by simpa using mu)
  refine ⟨_,B,turn,by simpa using promote,⟨?_,gap,?_⟩,?_⟩
  · apply pt.pin_change
    rintro _ (rfl|rfl|rfl)
    · exact arm.not_leaf
    · exact j.middle j' xu
    · exact g.not_leaf
  · intro p q d nx a h'
    have nz : p ≠ z := fun eq => oz k (eq ▸ a.1)
    have nu : p ≠ u := fun eq => kl (A.owner a.1 (eq.symm ▸ g.1))
    rw [State.change_off cl h'.left (fun h => h.elim nx (fun t => t.elim nz nu))]
    exact a.hue (pt.runs k) h'
  intro m mk ml
  apply fixed
  rintro p hp (rfl | rfl | rfl)
  · exact mk (A.owner hp side.onL)
  · exact oz m hp
  · exact ml (A.owner hp g.1)

#print axioms Shared.turn
end Family
end Network.Net
