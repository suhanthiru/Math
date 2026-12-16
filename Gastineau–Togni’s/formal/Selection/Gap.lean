import Selection.Stuck
import Selection.Flip

/-! Locate the only possible exceptional gap. All its positions other
than the prescribed one are linked or next to a link. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {g x p q : V} {c d : C} {ban : V → Prop}

theorem Facing.mark_flip (r : b.Rules) (m : b.mark p)
    (near : ∀ {x}, b.Adj g x → b.Clean x) :
    ∃ e, b.Facing (b.own p) (b.own p) e ∧ ¬b.Hit e g := by
  have forward : b.Facing (b.own p) (b.own p) (b.next p) :=
    .ofFirst ⟨b.onext _,r.mark_adj (b.adj_next _) m,r.mark_two (b.two_next _) m,
      .inl ⟨by simpa using m,rfl⟩⟩
  have backward : b.Facing (b.own p) (b.own p) (b.prev (b.prev p)) := by
    have cl := r.mark_adj (b.adj_sym (b.adj_prev p)) m
    refine ⟨by simp,?_,.inr ?_⟩
    · rintro _ (rfl|rfl)
      · exact r.mark_two (.inr (by simp)) m
      simpa using And.intro cl.1 cl.2.1
    rw [b.np,b.np]
    exact ⟨cl,.inl ⟨m,rfl⟩⟩
  by_cases h : b.Hit (b.next p) g
  · have far := h.resolve_left (fun eq => (near (.inr eq.symm)).2.1 m)
    refine ⟨_,backward,?_⟩
    rintro (u|u)
    · have t : b.next (b.next g) = p := by rw [u]; simp
      rw [far] at t
      exact b.nx4 _ t
    · rw [b.np] at u
      exact (near (.inl (by rw [u,b.np]))).2.1 m
  exact ⟨_,forward,h⟩

def Resolved (b : Board V C) (ban : V → Prop) :=
  ∃ f, b.Solution f ∧ ∀ c, ¬b.SetAside c → b.Avoids ban (f c)

theorem Outside.reduce (o : b.Outside ban) (r : b.Rules) :
    b.Resolved ban ∨ ∃ g d, ban g ∧ b.Gap g d := by
  apply otherwise
  intro fail
  obtain ⟨A⟩ := b.arrows r
  have block : ∃ g, ban g ∧ b.Forced (b.own g) ∧ b.Hit (A.first (b.own g)) g := by
    apply Classical.byContradiction
    intro no
    apply fail
    apply o.solve r A
    intro c fc g hit bg
    have eq := (b.hit_own hit).trans (A.early _ fc).own
    exact no ⟨g,bg,eq.symm ▸ fc,by rw [eq]; exact hit⟩
  obtain ⟨g,bg,fg,_⟩ := block
  let c := b.own g
  have need : ∀ e, b.Facing c (A.aim c) e → b.Hit e g := by
    intro e he
    obtain ⟨B,_,use⟩ := A.change c he
    apply Classical.byContradiction
    intro skip
    apply fail
    apply o.solve r B
    intro d fd p hit bp
    have od := (b.hit_own hit).trans (B.early _ fd).own
    have eq := o.unique bp bg (show b.rk p = b.rk g from
      (congrArg b.rank od).trans ((b.forced_top r fd).trans (b.forced_top r fg).symm))
    have dc : d = c := od.symm.trans (congrArg b.own eq)
    rw [dc,use,eq] at hit
    exact skip hit
  have anchor : ∃ p, b.own p = c ∧ b.Anchor c (A.aim c) p := by
    have early := A.early c fg
    rcases early.dir with h|h
    · exact ⟨_,(b.oprev _).trans early.own,h.2⟩
    · exact ⟨_,(b.onext _).trans ((b.onext _).trans early.own),h.2⟩
  obtain ⟨p,op,ap⟩ := anchor
  rcases ap with ⟨m,eq⟩|⟨u,pu,ou⟩
  · obtain ⟨e,he,skip⟩ := Facing.mark_flip r m (o.next bg)
    rw [op] at he
    exact False.elim (skip (need e (eq.symm ▸ he)))
  have stuck : b.Stuck g (A.aim c) := ⟨⟨p,u,op,ou,pu⟩,need⟩
  exact ⟨g,_,bg,stuck.shape r (o.clean bg) (o.next bg)⟩

namespace Gap
variable (h : b.Gap g d) (r : b.Rules)
include h

theorem sparse : ¬ b.Dense (b.own g) :=
  fun hd => (hd _ rfl).elim h.clean.1 (h.flank (b.adj_next g)).1

theorem touched (op : b.own p = b.own g) (ne : p ≠ g) :
    b.LinkTo p d ∨ ∃ q, b.Adj p q ∧ b.LinkTo q d := by
  rcases h.cover p op with bad|l|e|l
  · contradiction
  · exact .inl l
  · have alt := h.cover (b.prev p) ((b.oprev p).trans op)
    rw [b.np] at alt
    rcases alt with bad|l|bad|l
    · exact False.elim (b.gap (bad.trans e.symm))
    · exact .inr ⟨_,b.adj_sym (b.adj_prev p),l⟩
    · contradiction
    exact .inl l
  exact .inr ⟨_,b.adj_next _,l⟩

include r

theorem targets (op : b.own p = b.own g) (pq : b.link p q) : b.own q = d := by
  rcases h.touched op (fun eq => h.clean.1 ⟨_,eq ▸ pq⟩) with ⟨v,pv,ov⟩|⟨z,a,v,zv,ov⟩
  · exact (congrArg b.own (r.link_fun pq pv)).trans ov
  exact (r.target (.inl a) pq zv).trans ov

theorem quiet (op : b.own p = b.own g) : ¬b.mark p ∧ ¬b.Shared p := by
  by_cases eq : p = g
  · exact eq.symm ▸ h.clean.2
  rcases h.touched op eq with l|⟨z,a,l⟩
  · exact ⟨fun m => r.mark_free m l.linked,fun s => (r.shared_free s).1 l.linked⟩
  exact ⟨fun m => (r.mark_adj a m).1 l.linked,r.link_adj (b.adj_sym a) l.linked⟩

theorem different : b.own g ≠ d := by
  obtain ⟨y,xy,oy⟩ := h.plus
  have no := r.link_diff xy
  simpa [oy] using no

theorem multi : b.Multi d := by
  obtain ⟨y,xy,oy⟩ := h.plus
  obtain ⟨u,vu,ou⟩ := h.minus
  refine ⟨y,u,oy,ou,⟨_,r.link_sym xy⟩,⟨_,r.link_sym vu⟩,?_⟩
  rintro rfl
  have eq := r.link_fun (r.link_sym xy) (r.link_sym vu)
  exact b.nx4 g (by rw [show b.next (b.next (b.next (b.next g))) =
      b.next (b.next (b.prev (b.prev g))) from congrArg (fun p => b.next (b.next p)) eq]; simp)

theorem top : b.rk g = 2 := by
  obtain ⟨y,xy,_⟩ := h.plus
  simpa using r.link_top xy

theorem partner (s : ¬b.Dense d) : b.Forced d := by
  by_cases m : b.HasMark d
  · obtain ⟨y,xy,oy⟩ := h.plus
    exact .inl ⟨m,oy ▸ r.link_top (r.link_sym xy)⟩
  exact .inr ⟨s,m,h.multi r⟩

end Gap
end Selection.Board
