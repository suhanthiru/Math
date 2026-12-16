import Selection.Finish

/-! Impose additional restrictions on representatives. All pairs of dense
partners remain set aside. The proof here only imposes the extra condition
on sparse cycles, where the given restriction can matter. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C}

theorem Policy.Limits.pinned {P : b.Policy} {R : b.Requests} {Q : V → Prop}
    (l : P.Limits R Q) (r : b.Rules) :
    ∃ f, b.Solution f ∧ (∀ c, ¬b.Dense c → Q (f c)) ∧
      ∀ c, b.Forced c → f c = P.f c := by
  obtain ⟨g,hg⟩ := P.stages_with R r l 3
  have full : P.Through R 3 g := fun c lt s => (hg c lt s).1
  obtain ⟨f,sol,same⟩ := b.assemble r (P.sparse R r full)
  refine ⟨f,sol,?_,?_⟩
  · intro c hs
    rw [same _ hs]
    exact (hg _ (Nat.lt_succ_of_le (b.bound _)) hs).2
  intro c fc
  have s := b.forced_sparse r fc
  rw [same c s]
  rcases (full _ (Nat.lt_succ_of_le (b.bound _)) s).2.2.2 with h|h
  · exact h.2
  exact False.elim (h.1 fc)

theorem Policy.Limits.solve {P : b.Policy} {R : b.Requests} {Q : V → Prop}
    (l : P.Limits R Q) (r : b.Rules) :
    ∃ f, b.Solution f ∧ ∀ c, ¬b.Dense c → Q (f c) := by
  obtain ⟨f,sol,safe,_⟩ := l.pinned r
  exact ⟨f,sol,safe⟩

theorem Solution.no_conflict {f : C → V} (sol : b.Solution f) {c d : C}
    (wc : ¬b.SetAside c) (wd : ¬b.SetAside d) : ¬ b.Conflict (f c) (f d) := by
  intro h
  rcases h with ⟨x,y,hx,xy,hy⟩ | ⟨x,y,hx,xy,hy⟩ | ⟨x,y,hx,xy,hy⟩
  · have no := (sol.safe c wc).1 _ _ hx xy
    rw [(b.near_own hy).trans (sol.correct d wd).1] at no
    exact no hy
  · have no := (sol.safe d wd).1 _ _ hx xy
    rw [(b.near_own hy).trans (sol.correct c wc).1] at no
    exact no hy
  · have no := (sol.safe c wc).2 _ _ hx xy
    rw [(b.hit_own hy).trans (sol.correct d wd).1] at no
    exact no hy

def Avoids (b : Board V C) (ban : V → Prop) (e : V) :=
  ∀ p, b.Hit e p → ¬ban p

theorem avoids_supported {ban : V → Prop}
    (clean : ∀ x y, ban x → b.Adj x y → ¬b.Shared y)
    {e : V} (sup : b.Supported e) : b.Avoids ban e := by
  intro p hp bad
  obtain ⟨t,adj,share⟩ := sup _ hp
  exact clean p t bad adj share

theorem Policy.ind_avoid (P : b.Policy) (r : b.Rules) {c : C}
    (s : ¬b.Dense c) (nf : ¬b.Forced c) (nd : ¬b.Defer c) :
    b.Independent c P.Avoid := by
  intro x y hx ha ax ay'
  by_cases m : b.mark x
  · exact P.clean_not_avoid (r.mark_adj ha m) ay'
  by_cases n : b.mark y
  · exact P.clean_not_avoid (r.mark_adj (b.adj_sym ha) n) ax
  exact P.bad_independent r s nf nd hx ha (ax.resolve_right m) (ay'.resolve_right n)

theorem Policy.ban_left (P : b.Policy) (r : b.Rules) {R : b.Requests} {e : V}
    (h : R.Ban e) (bad : P.Avoid (b.prev e)) : P.Block (b.prev e) := by
  obtain ⟨_,_,p,_⟩ := R.ends h
  obtain ⟨v,ev,hv⟩ := b.upward p
  exact P.avoid_adj r (b.adj_prev _) bad ev hv

theorem Policy.ban_right (P : b.Policy) (r : b.Rules) {R : b.Requests} {e : V}
    (h : R.Ban e) (bad : P.Avoid (b.next (b.next e))) : P.Block (b.next (b.next e)) := by
  obtain ⟨_,_,_,p,_⟩ := R.ends h
  obtain ⟨v,ev,hv⟩ := b.upward p
  exact P.avoid_adj r (b.adj_sym (b.adj_next _)) bad ev hv

/-- For odd orders the fourth power of next has no fixed point.
This is used when choosing on the opposite side of the same link. -/
theorem nx4 (b : Board V C) (p : V) : b.next (b.next (b.next (b.next p))) ≠ p := by
  intro eq
  obtain ⟨k,h⟩ := b.odd p
  have four : ∀ j, walk b.next (4*j) p = p := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ, walk_add,ih]
      exact eq
  by_cases even : k % 2 = 0
  · rw [show 2*k+1 = 4*(k/2)+1 by omega,walk_add,four] at h
    exact b.len1 _ h
  rw [show 2*k+1 = 4*(k/2)+3 by omega,walk_add,four] at h
  exact b.len1 _ ((congrArg b.next h).symm.trans eq)

end Selection.Board
