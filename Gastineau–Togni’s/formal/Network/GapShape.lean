import Network.Shape
import Packing.Gaps
import Selection.Resolve

/-! From the abstract selection failure to a numbered, induced graph. -/
namespace Network.Net.Family
open Packing.Local Packing.Gaps

variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {g : A.Slot} {d : C} {ban : A.Slot → Prop}

theorem Long.square (L : A.Long) : L.layout.NoSquare := by
  intro p q u v pu qv a b
  have s := L.adj a
  have t := L.adj b
  exact no_square pu.1 (L.link_arm pu) (s.1.symm ▸ L.link_arm qv) s.2 t.2

theorem Long.panel_at (L : A.Long) (hi : A.High)
    (h : (L.layout.omitAt ban).Gap g d)
    (iso : (L.layout.omitAt ban).Isolated d g.1) :
    ∃ (K : Panel L) (F : K.Numbering), K.b = d ∧ F.I.slot 0 = g ∧ F.linked 2 0 := by
  let B := L.layout.omitAt ban
  have r : B.Rules := Selection.Board.omit_rules (L.rules hi) ban
  obtain ⟨u,l,ou⟩ := h.plus
  change u.1 = d at ou
  change L.layout.link (A.next (A.next g)) u at l
  have ip : A.Interacts g.1 := ⟨_,_,.inl (L.direct (p := A.next (A.next g)) l)⟩
  have iq : A.Interacts u.1 := ⟨_,_,.inl (L.direct (L.link_rev l))⟩
  have color : ∀ {k : C}, k = g.1 ∨ k = d → A.hue k = Hue.X := by
    rintro k (rfl|rfl)
    · exact Hue.inj (r.link_top (x := A.next (A.next g)) l)
    rw [←ou]
    exact Hue.inj (r.link_top (x := u) (r.link_sym l))
  have clear : ∀ {p : A.Slot}, p.1 = g.1 ∨ p.1 = d → ¬L.layout.mark p := by
    intro p hp
    exact hp.elim (fun op => (h.quiet r op).1) (fun op => (iso p op).1.1)
  let K : Panel L := ⟨hi,g.1,d,h.different r,L _ ip,L d (ou ▸ iq),
    fun a => h.targets r a,fun {p q} op => (iso p op).2 q,color,clear⟩
  have right : ∃ J : A.Index d, J.slot 0 = u := by
    obtain ⟨k,i⟩ := u
    change k = d at ou
    subst k
    exact ⟨⟨i⟩,rfl⟩
  obtain ⟨J,eq⟩ := right
  let I : A.Index g.1 := ⟨g.2⟩
  refine ⟨K,⟨I,J⟩,rfl,rfl,?_⟩
  change L.layout.link (I.slot 2) (J.slot 0)
  rw [eq]
  exact l

namespace Panel.Numbering
variable {K : Panel L} (F : K.Numbering)

theorem five (F : K.Numbering) (h : L.layout.Five K.b) : K.m = 5 := by
  have eq : F.J.slot 5 = F.J.slot 0 := h (F.J.slot 0) rfl
  have hn := K.m5
  by_cases lt : 5 < K.m
  · have := F.J.inj lt K.mpos eq
    contradiction
  omega

theorem blank {i : Nat} (h : ¬L.layout.Linked (F.I.slot i)) : F.code i = 0 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,l,_⟩ := F.read no
  exact h ⟨_,l⟩

theorem pattern (h : (L.layout.omitAt ban).Gap (F.I.slot 0) K.b)
    (origin : F.linked 2 0) (hm : K.m = 5)
    (bad : ¬(L.layout.omitAt ban).Compatible (F.I.slot 0) K.b) :
    Pattern K.n F.code := by
  have hn := K.n5
  have endPos : A.next (F.I.slot (K.n-1)) = F.I.slot 0 := by
    rw [←F.I.succ,show K.n-1+1=K.n by omega]
    exact F.I.period 0
  refine ⟨hn,?_,⟨F.blank h.clean.1,F.blank (h.flank (.inl rfl)).1,F.write K.mpos origin⟩,
    F.blank (h.flank (.inr endPos)).1,F.wrap 0,fun i => hm ▸ F.bound i,fun _ _ => F.unique,?_,?_⟩
  · obtain ⟨k,hk⟩ := (A.ring K.a).odd
    change K.n = 2*k+1 at hk
    omega
  · intro i lo hi
    rw [←hm]
    apply F.join
    rcases h.cover (F.I.slot i) rfl with eq|l|eq|l
    · have := F.I.inj (by omega : i < K.n) K.npos eq
      omega
    · exact .inl l.linked
    · have := F.I.inj hi K.npos eq
      omega
    exact .inr l.linked
  intro i hi
  rw [←hm]
  apply F.window
  intro j
  apply Classical.byContradiction
  intro ok
  apply bad
  refine ⟨F.I.slot (i+1),F.J.slot j,rfl,rfl,?_,?_⟩
  · rintro (eq|eq)
    · have := F.I.inj K.npos (by omega : i+1 < K.n) eq
      omega
    have := F.I.inj K.npos (by omega : i+2 < K.n) eq
    omega
  · rintro (c|c|⟨p,q,hp,pq,hq⟩)
    · exact ok (.inl c)
    · exact ok (.inr (.inl c))
    exact ok (.inr (.inr ⟨p,q,hp,pq.1,hq⟩))

theorem consecutive {i j : Nat} (h : F.chord i j) : i+1 ≠ j := by
  rintro rfl
  have eq : A.next (F.pos i) = F.pos (i+1) := by
    by_cases hi : i < K.n
    · rw [F.left hi,F.left ((F.eq_side h.2.2.1).mp hi),F.I.succ]
    simp only [pos,if_neg hi,if_neg (show ¬i+1 < K.n by omega),
      show i+1-K.n=i-K.n+1 by omega,F.J.succ]
  apply h.arm.not_side
  unfold vertex
  rw [←eq]
  exact A.on_side _

end Panel.Numbering
end Network.Net.Family
