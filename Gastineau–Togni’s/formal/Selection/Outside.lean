import Selection.Limited

/-! When the root is outside the cycles, omit contacts at that particular
center. Both incident positions will be avoided in the final solution. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {x y g e : V} {c d : C} {ban : V → Prop}

def omitAt (b : Board V C) (ban : V → Prop) : Board V C :=
  { b with meet := fun p q => b.meet p q ∧ ¬ ban p ∧ ¬ ban q }

theorem omit_shared (s : (b.omitAt ban).Shared x) : b.Shared x := by
  obtain ⟨p,u⟩ := s
  exact ⟨p,u.1⟩

theorem omit_clean (h : b.Clean x) : (b.omitAt ban).Clean x :=
  ⟨h.1,h.2.1,fun s => h.2.2 (omit_shared s)⟩

theorem omit_rules (r : b.Rules) (ban : V → Prop) : (b.omitAt ban).Rules := by
  refine ⟨r.link_sym,r.link_fun,r.link_diff,r.link_top,?_,?_,?_,?_,?_,r.mark_free,
    ?_,r.mark_two,?_,r.target,?_,?_,?_⟩
  · intro x h
    exact r.len3 (h.imp id omit_shared)
  · exact fun ⟨m,p,q⟩ => ⟨r.meet_sym m,q,p⟩
  · exact fun h => r.meet_diff h.1
  · exact fun h j ne => ⟨r.meet_clique h.1 j.1 ne,h.2.1,j.2.2⟩
  · exact fun s => r.shared_free (omit_shared s)
  · exact fun a m => omit_clean (r.mark_adj a m)
  · exact fun a l s => r.link_adj a l (omit_shared s)
  · exact fun a h j => r.adj_types a h.1 j.1
  · exact fun a h j => r.adj_down a h.1 j.1
  · exact fun a h j => r.transfer a h.1 j.1

theorem restore_solution (r : b.Rules) {f : C → V} (s : (b.omitAt ban).Solution f)
    (safe : ∀ c, ¬b.SetAside c → b.Avoids ban (f c)) : b.Solution f := by
  refine ⟨s.correct,fun c wc => ⟨(s.safe c wc).1,?_⟩⟩
  intro p q h m i
  have wq : ¬b.SetAside (b.own q) := by
    exact fun t => ((b.dense_info r t.1).2.1 _ rfl).1 ⟨p,r.meet_sym m⟩
  exact (s.safe c wc).2 _ _ h ⟨m,safe c wc _ h,safe _ wq _ i⟩ i

structure Outside (b : Board V C) (ban : V → Prop) : Prop where
  clean : ∀ {p}, ban p → b.Clean p
  next : ∀ {p q}, ban p → b.Adj p q → b.Clean q
  unique : ∀ {p q}, ban p → ban q → b.rk p = b.rk q → p = q

namespace Outside
variable (o : b.Outside ban)
include o

theorem sparse (g : ban x) : ¬b.Dense (b.own x) :=
  fun h => (h x rfl).elim (o.clean g).1 (o.next g (b.adj_next x)).1

theorem silent {x y : V} (hx : ban x) (h : b.Hit e x) (i : b.Hit e y) : b.Clean y := by
  by_cases eq : x = y
  · exact eq ▸ o.clean hx
  exact o.next hx (b.two_hit h i eq)

theorem linked (h : b.Hit e x) (l : b.Linked x) : b.Avoids ban e :=
  fun _ i j => (o.silent j i h).1 l

theorem alone (g : ban x) (h : b.own e = b.own x) (skip : ¬b.Hit e x) : b.Avoids ban e := by
  intro p hp bp
  exact skip (o.unique bp g (congrArg b.rank ((b.hit_own hp).trans h)) ▸ hp)

theorem limits (r : b.Rules) (P : b.Policy) (R : b.Requests)
    (fixed : ∀ c, b.Forced c → b.Avoids ban (P.f c)) :
    P.Limits R (b.Avoids ban) := by
  refine ⟨fixed,fun _ _ h => avoids_supported (fun _ _ bp a => (o.next bp a).2.2) h,?_⟩
  intro c s nf nd
  let B := fun p => P.Avoid p ∨ ban p
  have ind : b.Independent c B := by
    intro p q op a u v
    rcases u with h|h <;> rcases v with j|j
    · exact P.ind_avoid r s nf nd op a h j
    · exact P.clean_not_avoid (o.next j (b.adj_sym a)) h
    · exact P.clean_not_avoid (o.next h a) j
    exact b.adj_diff a (o.unique h j (congrArg b.rank (b.adj_own a)))
  have flank : ∀ p, b.own p = c → R.Ban p → B (b.prev p) → B (b.next (b.next p)) → False := by
    intro p _ h hl hr
    obtain ⟨_,_,a,d,_⟩ := R.ends h
    obtain ⟨u,pu,_⟩ := a.2.1
    obtain ⟨v,qv,_⟩ := d.2.1
    have l := hl.resolve_right (fun t => (o.next t (b.adj_prev p)).2.2 ⟨_,pu⟩)
    have j := hr.resolve_right (fun t => (o.next t (b.adj_sym (b.adj_next _))).2.2 ⟨_,qv⟩)
    exact P.flank r R h (P.ban_left r h l) (P.ban_right r h j)
  obtain ⟨e,oe,ok,free⟩ := b.free_edge c _ R.Ban ind (fun _ _ => R.matching) flank
  exact ⟨e,oe,fun p h v => ok p h (.inl v),free,fun p h v => ok p h (.inr v)⟩

theorem solve (r : b.Rules) (A : b.Arrows)
    (fixed : ∀ c, b.Forced c → b.Avoids ban (A.first c)) :
    ∃ f, b.Solution f ∧ ∀ c, ¬b.SetAside c → b.Avoids ban (f c) := by
  obtain ⟨R⟩ := b.requests r
  obtain ⟨P,_,choice⟩ := A.policy_choice r
  have safe : ∀ c, b.Forced c → b.Avoids ban (P.f c) := by
    intro c fc
    rcases choice c with eq | ⟨_,⟨p,hp,l⟩,_⟩
    · rw [eq]; exact fixed c fc
    exact o.linked hp l
  obtain ⟨f,sol,away⟩ := (o.limits r P R safe).solve r
  refine ⟨f,sol,?_⟩
  intro c wc p hit bp
  have eq := (b.hit_own hit).trans (sol.correct c wc).1
  exact away c (eq ▸ o.sparse bp) _ hit bp

end Outside
end Selection.Board
