import Selection.Fixed
import Selection.Runs

/-! Control of blocked positions and forbidden edges, including their
possible overlap at a center meeting all three types. -/
namespace Selection.Board

variable {V C : Type} (b : Board V C)

structure Requests where
  req : C → Request V
  definedAt : ∀ c, b.Defer c → b.Menu c (req c)
  noneAt : ∀ c, ¬b.Defer c → req c = none

theorem requests (r : b.Rules) : Nonempty b.Requests := by
  classical
  have aux : ∀ c, ∃ a, (b.Defer c → b.Menu c a) ∧ (¬b.Defer c → a = none) := by
    intro c
    by_cases h : b.Defer c
    · obtain ⟨a,m⟩ := b.menu r h.2.2
      exact ⟨a,fun _ => m,fun hh => False.elim (hh h)⟩
    · exact ⟨none,fun hh => False.elim (h hh),fun _ => rfl⟩
  exact ⟨fun c => Classical.choose (aux c),fun c => (Classical.choose_spec (aux c)).1,
    fun c => (Classical.choose_spec (aux c)).2⟩

theorem exclusive_unique {c d : C} {x : V} (hc : b.Exclusive c x) (hd : b.Exclusive d x) :
    c = d := by
  obtain ⟨p,xp,op⟩ := hc.2.1
  exact op.symm.trans (hd.2.2.1 p xp)

theorem upward {c : C} {x : V} (h : b.Exclusive c x) :
    ∃ u, b.meet x u ∧ b.rk x < b.rk u := by
  obtain ⟨u,xu,ou⟩ := h.2.1
  exact ⟨u,xu,by simpa [rk,ou] using h.1⟩

theorem separated_types (r : b.Rules) {x y u : V} (adj : b.Adj x y)
    (xu : b.meet x u) (hi : b.rk x < b.rk u) : ¬ b.Down y ∧ ¬ b.Linked y := by
  constructor
  · rintro ⟨v,yv,lo⟩
    have eq := r.adj_types adj xu yv
    have hxy : b.rk x = b.rk y := congrArg b.rank (b.adj_own adj)
    omega
  · exact fun l => r.link_adj (b.adj_sym adj) l ⟨u,xu⟩

namespace Requests
variable {b} (R : b.Requests)

def Ban (e : V) := ∃ c u v, R.req c = some (u,v) ∧ b.Hit e u ∧ b.Hit e v

theorem info {c : C} {u v : V} (h : R.req c = some (u,v)) :
    b.Defer c ∧ b.own u = b.own v ∧ u ≠ v ∧ b.Exclusive c u ∧ b.Exclusive c v := by
  have hd : b.Defer c := by
    apply Classical.byContradiction
    intro hn
    rw [R.noneAt c hn] at h
    contradiction
  exact ⟨hd,(R.definedAt c hd).info _ _ h⟩

theorem ends {e : V} (ban : R.Ban e) :
    ∃ c, b.Defer c ∧ b.Exclusive c e ∧ b.Exclusive c (b.next e) ∧
    (R.req c = some (e,b.next e) ∨ R.req c = some (b.next e,e)) := by
  obtain ⟨c,u,v,h,hu,hv⟩ := ban
  obtain ⟨hd,_,ne,eu,ev⟩ := R.info h
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact False.elim (ne rfl)
  · exact ⟨c,hd,eu,ev,.inl h⟩
  · exact ⟨c,hd,ev,eu,.inr h⟩
  · exact False.elim (ne rfl)

theorem matching {e : V} (ban : R.Ban e) : ¬ R.Ban (b.next e) := by
  intro ban'
  obtain ⟨c,_,_,hc,h⟩ := R.ends ban
  obtain ⟨d,_,hd,_,g⟩ := R.ends ban'
  have eq := b.exclusive_unique hc hd
  subst d
  have n1 := b.len1 e
  have n2 := b.len2 e
  grind

theorem no_ban {e : V} (no : ∀ x y, b.Hit e x → b.meet x y → ¬ b.rk x < b.rk y) :
    ¬ R.Ban e := by
  intro h
  obtain ⟨_,_,ex,_,_⟩ := R.ends h
  obtain ⟨u,eu,hi⟩ := b.upward ex
  exact no _ _ (b.left _) eu hi

end Requests

namespace Policy
variable {b} (P : b.Policy)

def Sends (d : C) (x : V) :=
  b.Forced d ∧ ∃ u, b.Hit (P.f d) u ∧ b.meet x u

def Block (x : V) := ∃ d, P.Sends d x

theorem usage (r : b.Rules) {d : C} {x : V} (h : P.Sends d x) :
    ¬ b.Silent (P.f d) ∧ b.meet x (b.focus (P.f d)) ∧
      b.own (b.focus (P.f d)) = d ∧ b.rk (b.focus (P.f d)) = 2 := by
  obtain ⟨fd,u,hu,xu⟩ := h
  have sh : b.Shared u := ⟨x,r.meet_sym xu⟩
  have ns : ¬b.Silent (P.f d) := fun si => si _ hu sh
  have eq := (P.witness d fd ns).used hu sh
  have ho := (b.focus_own _).trans (P.own d fd)
  exact ⟨ns,eq ▸ xu,ho,by simp [rk,ho,b.forced_top r fd]⟩

theorem up (r : b.Rules) {x : V} (h : P.Block x) :
    ∃ u, b.meet x u ∧ b.rk x < b.rk u := by
  obtain ⟨_,s⟩ := h
  obtain ⟨_,m,_,rk⟩ := P.usage r s
  have ne := r.meet_diff m
  have bound : b.rk x ≤ 2 := b.bound _
  exact ⟨_,m,by omega⟩

theorem diff (r : b.Rules) {x y : V} {d c : C} (hx : P.Sends d x)
    (hy : P.Sends c y) (ho : b.own x = b.own y) (ne : x ≠ y) : d ≠ c := by
  intro eq
  subst c
  have x' := (P.usage r hx).2.1
  have y' := (P.usage r hy).2.1
  exact ne (b.meet_uniq r (r.meet_sym x') (r.meet_sym y') (congrArg b.rank ho))

/-- Use transfer in just one direction. -/
theorem force (r : b.Rules) {x y v : V} {d c : C} (adj : b.Adj x y)
    (hx : P.Sends d x) (yv : b.meet y v) (ov : b.own v = c)
    (rv : b.rk v = 2) (ne : d ≠ c) : P.a d = c ∧ b.Partner c d := by
  obtain ⟨ns,xu,ou,ru⟩ := P.usage r hx
  have hne : b.own (b.focus (P.f d)) ≠ b.own v := by rw [ou,ov]; exact ne
  have ht : b.Two (b.focus (P.f d)) (b.back (P.f d)) := b.focus_two _
  have tr := r.transfer adj xu yv ru rv hne ht
  rcases (P.witness _ hx.1 ns).witness ns with ⟨m,_⟩ | ⟨q,pq,oq⟩
  · exact False.elim (tr.1 m)
  · have qc := (tr.2 q pq).trans ov
    exact ⟨oq.symm.trans qc,q,_,qc,(b.back_own _).trans (P.own _ hx.1),r.link_sym pq⟩

theorem independent (r : b.Rules) {x y : V} (ha : b.Adj x y)
    (hx : P.Block x) (hy : P.Block y) : False := by
  obtain ⟨c,sx⟩ := hx
  obtain ⟨d,sy⟩ := hy
  obtain ⟨sc,xu,ou,ru⟩ := P.usage r sx
  obtain ⟨sd,yv,ov,rv⟩ := P.usage r sy
  have ne := P.diff r sx sy (b.adj_own ha) (b.adj_diff ha)
  exact P.separate c d sx.1 sy.1 sc sd ne (P.force r ha sx yv ov rv ne).1
    (P.force r (b.adj_sym ha) sy xu ou ru ne.symm).1

/-- A block next to either endpoint of a request forces that request to
come from the top type. Its sender must be linked to the requester. -/
theorem requester (r : b.Rules) {x y : V} {c d : C} (ha : b.Adj x y)
    (sx : P.Sends d x) (de : b.Defer c) (ey : b.Exclusive c y) :
    b.Partner c d := by
  obtain ⟨v,yv,ov⟩ := ey.2.1
  obtain ⟨_,xu,_,ru⟩ := P.usage r sx
  have rv := (r.adj_types ha xu yv).symm.trans ru
  have ne : d ≠ c := fun he => de.2.1 (he ▸ sx.1)
  exact (P.force r ha sx yv ov rv ne).2

theorem flank (r : b.Rules) (R : b.Requests) {e : V} (ban : R.Ban e)
    (hl : P.Block (b.prev e)) (hr : P.Block (b.next (b.next e))) : False := by
  obtain ⟨c,de,x,y,_⟩ := R.ends ban
  obtain ⟨d,sd⟩ := hl
  obtain ⟨a,sa⟩ := hr
  have ne : b.prev e ≠ b.next (b.next e) := by
    intro h
    obtain ⟨z,ez,_⟩ := x.2.1
    exact r.len3 (.inr ⟨z,ez⟩) ((congrArg b.next h).symm.trans (b.np _))
  have diff := P.diff r sd sa (by simp) ne
  obtain ⟨p,q,op,oq,pq⟩ := P.requester r (b.adj_prev _) sd de x
  obtain ⟨u,v,ou,ov,uv⟩ := P.requester r (b.adj_sym (b.adj_next _)) sa de y
  have pm : p ≠ u := by
    intro he
    subst u
    exact diff (oq.symm.trans ((congrArg b.own (r.link_fun pq uv)).trans ov))
  have multi : b.Multi c := ⟨p,u,op,ou,⟨q,pq⟩,⟨v,uv⟩,pm⟩
  have nm : ¬b.HasMark c := fun h => de.2.1 (.inl ⟨h,op ▸ r.link_top pq⟩)
  exact de.2.1 (.inr ⟨de.1,nm,multi⟩)

end Policy
end Selection.Board
