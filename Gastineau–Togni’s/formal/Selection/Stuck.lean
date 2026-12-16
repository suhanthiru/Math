import Selection.Outside

/-! Try both directions beyond every link to an assigned partner.
Failure forces an almost dense cycle with a single longer gap. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {g x p q : V} {c d : C} {ban : V → Prop}

def LinkTo (b : Board V C) (p : V) (d : C) := ∃ t, b.link p t ∧ b.own t = d
theorem LinkTo.linked (l : b.LinkTo p d) : b.Linked p := ⟨_,l.choose_spec.1⟩

/-- The gap of length three has g as its middle position. -/
structure Gap (b : Board V C) (g : V) (d : C) : Prop where
  clean : b.Clean g
  flank : ∀ {x}, b.Adj g x → b.Clean x
  plus : b.LinkTo (b.next (b.next g)) d
  minus : b.LinkTo (b.prev (b.prev g)) d
  cover : ∀ x, b.own x = b.own g →
    x = g ∨ b.LinkTo x d ∨ b.next x = g ∨ b.LinkTo (b.next x) d

structure Stuck (b : Board V C) (g : V) (d : C) : Prop where
  part : b.Partner (b.own g) d
  need : ∀ e, b.Facing (b.own g) d e → b.Hit e g

theorem Facing.link_after (r : b.Rules) (h : b.LinkTo p d)
    (n : ¬b.Linked (b.next p)) (t : ¬b.Linked (b.next (b.next p))) :
    b.Facing (b.own p) d (b.next p) := by
  have l := h.linked
  have f : ¬b.mark (b.next p) := fun m =>
    (r.mark_adj (b.adj_sym (b.adj_next _)) m).1 l
  have k : ¬b.mark (b.next (b.next p)) := fun m =>
    (r.mark_two (b.two_sym (b.two_next _)) m).1 l
  exact .ofFirst ⟨b.onext _,⟨n,f,r.link_adj (b.adj_next _) l⟩,⟨t,k⟩,
    .inr (by rw [b.pn]; exact h)⟩

theorem Facing.link_before (r : b.Rules) (h : b.LinkTo p d)
    (n : ¬b.Linked (b.prev p)) (t : ¬b.Linked (b.prev (b.prev p))) :
    b.Facing (b.own p) d (b.prev (b.prev p)) := by
  have l := h.linked
  have f : ¬b.mark (b.prev p) := fun m => (r.mark_adj (b.adj_prev p) m).1 l
  have k : ¬b.mark (b.prev (b.prev p)) := fun m =>
    (r.mark_two (.inl (by simp)) m).1 l
  refine ⟨by simp,?_,.inr ?_⟩
  · rintro _ (rfl | rfl)
    · exact ⟨t,k⟩
    simpa using And.intro n f
  rw [b.np,b.np]
  exact ⟨⟨n,f,r.link_adj (b.adj_sym (b.adj_prev p)) l⟩,.inr h⟩

theorem LinkTo.neighbor (h : b.LinkTo p d) (r : b.Rules)
    (close : b.Adj p x ∨ b.Two p x) (l : b.Linked x) : b.LinkTo x d := by
  obtain ⟨q,pq,oq⟩ := h
  obtain ⟨y,xy⟩ := l
  exact ⟨_,xy,(r.target close pq xy).symm.trans oq⟩

namespace Stuck
variable (s : b.Stuck g d) (r : b.Rules) (cl : b.Clean g)
    (ne : ∀ {x}, b.Adj g x → b.Clean x)

include s r ne

theorem forward (op : b.own p = b.own g) (l : b.LinkTo p d)
    (abs : ¬ b.LinkTo (b.next p) d) (abs' : ¬ b.LinkTo (b.next (b.next p)) d) :
    b.next (b.next p) = g := by
  have step := Facing.link_after r l (fun a => abs (l.neighbor r (.inl (b.adj_next _)) a))
    (fun a => abs' (l.neighbor r (.inr (b.two_next _)) a))
  rcases s.need _ (op ▸ step) with h|h
  · exact False.elim ((ne (.inr h.symm)).1 l.linked)
  exact h.symm

theorem backward (op : b.own p = b.own g) (l : b.LinkTo p d)
    (abs : ¬ b.LinkTo (b.prev p) d) (abs' : ¬ b.LinkTo (b.prev (b.prev p)) d) :
    b.prev (b.prev p) = g := by
  have step := Facing.link_before r l
    (fun a => abs (l.neighbor r (.inl (b.adj_sym (b.adj_prev _))) a))
    (fun a => abs' (l.neighbor r (.inr (.inr (by simp))) a))
  rcases s.need _ (op ▸ step) with h|h
  · exact h.symm
  rw [b.np] at h
  exact False.elim ((ne (.inl (by rw [h,b.np]))).1 l.linked)

include cl

theorem shape : b.Gap g d := by
  obtain ⟨u,v,ou,ov,uv⟩ := s.part
  have init : b.LinkTo u d := ⟨v,uv,ov⟩
  have minus : b.LinkTo (b.prev (b.prev g)) d := by
    obtain ⟨p,op,h,bad⟩ := b.boundary (fun p => b.LinkTo p d ∨ b.LinkTo (b.next p) d)
      ou (.inl init) (fun t => t.elim (fun a => cl.1 a.linked)
        (fun a => (ne (b.adj_next _)).1 a.linked))
    have no := not_or.mp bad
    have l := h.resolve_right no.1
    rw [←s.forward r ne (op.trans ou) l no.1 no.2,b.pn,b.pn]
    exact l
  have plus : b.LinkTo (b.next (b.next g)) d := by
    obtain ⟨p,op,h,bad⟩ := b.boundary_rev (fun p => b.LinkTo p d ∨ b.LinkTo (b.prev p) d)
      ou (.inl init) (fun t => t.elim (fun a => cl.1 a.linked)
        (fun a => (ne (b.adj_sym (b.adj_prev _))).1 a.linked))
    have no := not_or.mp bad
    have l := h.resolve_right no.1
    rw [←s.backward r ne (op.trans ou) l no.1 no.2,b.np,b.np]
    exact l
  refine ⟨cl,ne,plus,minus,?_⟩
  let cond := fun x => x = g ∨ b.LinkTo x d ∨ b.next x = g ∨ b.LinkTo (b.next x) d
  intro x ox
  apply b.forward cond ox.symm (.inl rfl)
  rintro p op (rfl|l|z|l)
  · exact .inr (.inr (.inr plus))
  · by_cases h : b.LinkTo (b.next p) d
    · exact .inr (.inl h)
    by_cases k : b.LinkTo (b.next (b.next p)) d
    · exact .inr (.inr (.inr k))
    exact .inr (.inr (.inl (s.forward r ne op l h k)))
  · exact .inl z
  · exact .inr (.inl l)

end Stuck
end Selection.Board
