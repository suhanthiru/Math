import Selection.Flip

/-! The additional local information available when the specified vertex
is a mark. The two positions next to it take the place of that mark in
the unavailable set on its cycle. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C}

structure RootMark (b : Board V C) (x : V) : Prop where
  mark : b.mark x
  low : b.rk x = 0
  long : b.next (b.next (b.next x)) ≠ x
  clear : ∀ p q z, b.Two x p → b.meet p q → b.Two q z → ¬b.mark z ∧ ¬b.Linked z
  six : ∀ p q u v, b.Adj p q → b.Adj u v → b.meet p u → ¬b.meet q v

namespace RootMark
variable {x y p q e : V} (m : b.RootMark x) (r : b.Rules) (P : b.Policy) (R : b.Requests)

include m r
theorem low_free : ¬b.Dense (b.own x) ∧ ¬b.Forced (b.own x) ∧ ¬b.Defer (b.own x) := by
  have z : b.rank (b.own x) = 0 := m.low
  refine ⟨fun d => (by decide : (0:Nat) ≠ 2) (z.symm.trans (b.dense_info r d).1),
    fun f => (by decide : (0:Nat) ≠ 2) (z.symm.trans (b.forced_top r f)),?_⟩
  rintro ⟨_,_,t,ot,⟨v,_,lt⟩,_⟩
  simp [rk,ot,z] at lt

theorem no_block (two : b.Two x p) : ¬P.Block p := by
  rintro ⟨c,sp⟩
  obtain ⟨live,h,_⟩ := P.usage r sp
  have t := m.clear _ _ _ two h (b.focus_two _)
  rcases (P.witness c sp.1 live).witness live with ⟨a,_⟩|⟨u,a,_⟩
  · exact t.1 a
  · exact t.2 ⟨u,a⟩

theorem quiet (near : b.Adj x p) (adj : b.Adj p y) : ¬ (P.Avoid y ∧ y ≠ x) ∧ ¬ b.Adj x y := by
  constructor
  · rintro ⟨h,ne⟩
    have eq := Ne.symm ne
    have two : b.Two x y := by
      rcases near with rfl|rfl <;> rcases adj with h|h
      · exact .inl h
      · exact False.elim (eq (b.next_inj h).symm)
      · exact False.elim (eq h)
      · exact .inr (congrArg _ h)
    have nd : ¬ b.Down y := by
      rintro ⟨v,_,lt⟩
      have oy := (b.adj_own near).trans (b.adj_own adj)
      have ry : b.rk y = 0 := (congrArg b.rank oy.symm).trans m.low
      omega
    exact m.no_block r P two (((h.resolve_right (r.mark_two two m.mark).2).resolve_left (r.mark_two two m.mark).1).resolve_left nd)
  · intro around
    have ne := b.adj_diff adj
    have xp := b.adj_diff near
    have xy := b.adj_diff around
    have long := m.long
    rcases near with a|a <;> rcases adj with h|h <;> rcases around with k|k
    all_goals grind [next_inj]

theorem independent : b.Independent (b.own x) (fun p => (P.Avoid p ∧ p ≠ x) ∨ b.Adj x p) := by
  intro p q op adj a d
  by_cases hp : b.Adj x p
  · exact not_or.mpr (m.quiet r P hp adj) d
  by_cases hq : b.Adj x q
  · exact not_or.mpr (m.quiet r P hq (b.adj_sym adj)) a
  obtain ⟨s,nf,nd⟩ := m.low_free r
  exact P.ind_avoid r s nf nd op adj (a.resolve_right hp).1 (d.resolve_right hq).1

theorem left (ban : R.Ban e) (a : b.Adj x (b.prev e)) : b.next (b.next x) = e := by
  rcases a with left|right
  · exact (congrArg b.next left).trans (b.np _)
  have eq : e = x := (b.np _).symm.trans right
  obtain ⟨_,_,h,_⟩ := R.ends ban
  obtain ⟨u,t,_⟩ := h.2.1
  exact False.elim ((r.shared_free ⟨u,t⟩).2 (eq.symm ▸ m.mark))

theorem right (ban : R.Ban e) (a : b.Adj x (b.next (b.next e))) :
    b.next (b.next (b.next e)) = x := by
  rcases a with left|right
  · have eq : x = b.next e := b.next_inj left
    obtain ⟨_,_,_,h,_⟩ := R.ends ban
    obtain ⟨u,t,_⟩ := h.2.1
    exact False.elim ((r.shared_free ⟨u,t⟩).2 (eq ▸ m.mark))
  exact right

/-- If both flanks abut the mark then the only possible shared
positions are the two endpoints, contradicting the six-cycle rule. -/
theorem not_both (ban : R.Ban e) (a : b.Adj x (b.prev e))
    (d : b.Adj x (b.next (b.next e))) : False := by
  have left := m.left r R ban a
  have right := m.right r R ban d
  obtain ⟨c,_,first,_,_⟩ := R.ends ban
  obtain ⟨u,v,ue,uv,w,vw⟩ := first.2.2.2
  have ou := first.2.2.1 _ (r.meet_sym ue)
  have below : b.rk e < b.rk u := by simpa [rk,ou] using first.1
  have oe := r.adj_down uv ue vw below
  let within := fun t => t = x ∨ t = b.next x ∨ t = e ∨
    t = b.next e ∨ t = b.next (b.next e)
  have orbit : within w := by
    apply b.forward within oe (by simp [within])
    rintro t _ (rfl|rfl|rfl|rfl|rfl) <;> simp [within,left,right]
  have sh : b.Shared w := ⟨_,r.meet_sym vw⟩
  rcases orbit with eq|eq|eq|eq|eq
  · exact (r.shared_free sh).2 (eq.symm ▸ m.mark)
  · exact (r.mark_adj (b.adj_next _) m.mark).2.2 (eq ▸ sh)
  · have eq' := b.meet_uniq r (r.meet_sym ue) (eq ▸ r.meet_sym vw : b.meet e v)
      (congrArg b.rank (b.adj_own uv))
    exact b.adj_diff uv eq'
  · exact m.six u v _ _ uv (b.adj_next _) ue (eq ▸ vw)
  · exact (r.mark_adj (.inr right) m.mark).2.2 (eq ▸ sh)

end RootMark
end Selection.Board
