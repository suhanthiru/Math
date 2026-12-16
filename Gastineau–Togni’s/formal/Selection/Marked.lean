import Selection.Mark

/-! Solve the choices on the marked cycle and use the resulting policy
for the remaining cycles. -/
namespace Selection.Board.RootMark
variable {V C : Type} {b : Board V C} {x e : V}
    (m : b.RootMark x) (r : b.Rules) (P : b.Policy) (R : b.Requests)

include m r

theorem ok {p : V} (op : b.own p = b.own x) (shared : b.Shared p) (nb : ¬P.Block p) :
    ¬ ((P.Avoid p ∧ p ≠ x) ∨ b.Adj x p) := by
  rintro (⟨((link|down|used)|mk),_⟩|adj)
  · exact (r.shared_free shared).1 link
  · obtain ⟨v,_,lt⟩ := down
    have h := (congrArg b.rank op).trans m.low
    exact Nat.not_lt_zero _ (h ▸ lt : b.rk v < 0)
  · exact nb used
  · exact (r.shared_free shared).2 mk
  exact (r.mark_adj adj m.mark).2.2 shared

theorem fit :
    ∃ (Q : b.Policy) (e : V), b.own e = b.own x ∧ ¬R.Ban e ∧
      ∀ t, b.Hit e t → ¬((Q.Avoid t ∧ t ≠ x) ∨ b.Adj x t) := by
  obtain ⟨A⟩ := b.arrows r
  obtain ⟨P,aim,_⟩ := A.policy_choice r
  apply Classical.byContradiction
  intro fail
  have flanks : ∀ e, b.own e = b.own x → R.Ban e →
      ((P.Avoid (b.prev e) ∧ b.prev e ≠ x) ∨ b.Adj x (b.prev e)) →
      ((P.Avoid (b.next (b.next e)) ∧ b.next (b.next e) ≠ x) ∨ b.Adj x (b.next (b.next e))) → False := by
    intro e oe ban left right
    obtain ⟨c,de,a,d,_⟩ := R.ends ban
    rcases left with l|l
    · have block := P.ban_left r ban l.1
      obtain ⟨Q,n1,n2⟩ := A.unblock r aim (b.adj_prev e) block de a
      have ex : b.Shared e := by obtain ⟨u,t,_⟩ := a.2.1; exact ⟨u,t⟩
      have sh : b.Shared (b.prev e) := (P.bad_shared
          (l.1.resolve_right (fun mk => (r.mark_adj (b.adj_prev e) mk).2.2 ex))).resolve_left
        (fun t => r.link_adj (b.adj_prev e) t ex)
      have op := (b.oprev e).trans oe
      refine fail ⟨Q,_,op,fun h => R.matching h (by simpa using ban),?_⟩
      rintro t (rfl|rfl)
      · exact m.ok r Q op sh n1
      simpa using m.ok r Q oe ex n2
    · rcases right with a'|a'
      · have block := P.ban_right r ban a'.1
        have adj := b.adj_sym (b.adj_next (b.next e))
        obtain ⟨Q,n1,n2⟩ := A.unblock r aim adj block de d
        have ex : b.Shared (b.next e) := by obtain ⟨u,t,_⟩ := d.2.1; exact ⟨u,t⟩
        have sh : b.Shared (b.next (b.next e)) := (P.bad_shared
            (a'.1.resolve_right (fun mk => (r.mark_adj adj mk).2.2 ex))).resolve_left
          (fun t => r.link_adj adj t ex)
        have on' := (b.onext e).trans oe
        refine fail ⟨Q,_,on',R.matching ban,?_⟩
        rintro t (rfl|rfl)
        · exact m.ok r Q on' ex n2
        exact m.ok r Q ((b.onext _).trans on') sh n1
      exact m.not_both r R ban l a'
  obtain ⟨e,oe,free,nb⟩ := b.free_edge (b.own x) _ R.Ban (m.independent r P)
    (fun _ _ => R.matching) flanks
  exact fail ⟨P,e,oe,nb,free⟩

theorem solution :
    ∃ f, b.Solution f ∧ b.Avoids (b.Adj x) (f (b.own x)) := by
  obtain ⟨R⟩ := b.requests r
  obtain ⟨P,e,oe,nb,free⟩ := m.fit r R
  obtain ⟨s,nf,nd⟩ := m.low_free r
  have limits : P.Limits R (b.Avoids (b.Adj x)) := by
    refine ⟨?_,?_,?_⟩
    · intro d fd p hp adj
      have od := (b.adj_own adj).trans ((b.hit_own hp).trans (P.own _ fd))
      exact nf (od.symm ▸ fd)
    · intro t de _ p hp adj
      have ot := (b.adj_own adj).trans (b.hit_own hp)
      exact nd (ot.symm ▸ de)
    intro d sd fd dd
    by_cases eq : d = b.own x
    · subst d
      refine ⟨e,oe,?_,nb,fun _ h t => free _ h (.inr t)⟩
      intro t ht bad
      by_cases root : t = x
      case neg => exact free _ ht (.inl ⟨bad,root⟩)
      rcases ht with h|h
      · have ex := h.symm.trans root
        exact free _ (b.right e) (.inr (.inl (congrArg b.next ex.symm)))
      · have ex := h.symm.trans root
        exact free _ (b.left e) (.inr (.inr ex))
    obtain ⟨t,ot,av,n⟩ := P.available R r sd fd dd
    exact ⟨t,ot,av,n,fun p hp adj =>
      eq (ot.symm.trans ((b.hit_own hp).symm.trans (b.adj_own adj).symm))⟩
  obtain ⟨f,sol,works⟩ := limits.solve r
  exact ⟨f,sol,works _ s⟩

#print axioms solution
end Selection.Board.RootMark
