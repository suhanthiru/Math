import Selection.Lengths

/-! When the cycle to be postponed has length five, and the other cycle
is longer, do not choose the edge flanked by both of their links. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {g x p q e : V} {c d : C} {ban : V → Prop}

def Both (b : Board V C) (e : V) (c : C) :=
  b.LinkTo (b.prev e) c ∧ b.LinkTo (b.next (b.next e)) c

theorem Both.target {x' : C} (both : b.Both e c) (r : b.Rules) (h : b.Facing d x' e) :
    x' = c := by
  have aux : ∀ p, b.LinkTo p c → b.Anchor d x' p → x' = c := by
    rintro p ⟨q,pq,oq⟩ (⟨m,_⟩ | ⟨u,pu,ou⟩)
    · exact False.elim (r.mark_free m ⟨_,pq⟩)
    exact ou.symm.trans ((congrArg b.own (r.link_fun pu pq)).trans oq)
  rcases h.dir with h|h
  · exact aux _ both.1 h.2
  exact aux _ both.2 h.2

theorem Both.replace (both : b.Both e c) (r : b.Rules) (oe : b.own e = d)
    (few : Small (fun t => b.LinkTo t c)) (nf : ¬b.Five d) :
    ∃ u, b.Facing d c u ∧ ¬b.Both u c := by
  let p := b.prev e
  let q := b.next (b.next e)
  have op : b.own p = d := (b.oprev _).trans oe
  have oq : b.own q = d := by simp [q,oe]
  have first : b.LinkTo p c := both.1
  have last : b.LinkTo q c := both.2
  have eq : walk b.next 3 p = q := by simp [p,walk,q]
  have long := r.len3 (.inl first.linked)
  have neq : ∀ i j : Nat, i ≤ 6 → j ≤ 6 → i ≠ j → walk b.next i p ≠ walk b.next j p :=
    fun _ _ hi hj ne h => ne (b.short_inj op nf long hi hj h)
  have dis : ∀ i : Nat, 3 < i → i ≤ 6 → ¬ b.LinkTo (walk b.next i p) c := by
    intro i lo hi other
    rcases few p q _ first last other with bad|bad|bad
    · exact neq 0 3 (by decide) (by decide) (by decide) (bad.trans eq.symm)
    · exact neq 0 i (by decide) hi (by omega) bad
    exact neq 3 i (by decide) hi (by omega) (eq.trans bad)
  have n1 : ¬ b.Linked (b.next q) := by
    intro l
    have h := last.neighbor r (.inl (b.adj_next q)) l
    rw [←eq] at h
    exact dis 4 (by decide) (by decide) h
  have n2 : ¬ b.Linked (b.next (b.next q)) := by
    intro l
    have h := last.neighbor r (.inr (b.two_next q)) l
    rw [←eq] at h
    exact dis 5 (by decide) (by decide) h
  refine ⟨_,oq ▸ Facing.link_after r last n1 n2,?_⟩
  intro bad
  have h : b.LinkTo (b.next (b.next (b.next q))) c := bad.2
  rw [←eq] at h
  exact dis 6 (by decide) (by decide) h

namespace Gap
variable (h : b.Gap g d) (r : b.Rules)
include h r

theorem aim (s : ¬b.Dense d) (wide : b.Five (b.own g) → ¬b.Five d) :
    ∃ A : b.Arrows, b.Five (b.own g) → ¬ b.Both (A.first d) (b.own g) := by
  obtain ⟨A⟩ := b.arrows r
  by_cases bad : b.Five (b.own g) ∧ b.Both (A.first d) (b.own g)
  · have start := A.early d (h.partner r s)
    obtain ⟨u,face,no⟩ := bad.2.replace r start.own (h.few r bad.1) (wide bad.1)
    obtain ⟨B,_,use⟩ := A.change d (show b.Facing d (A.aim d) u by
      rw [bad.2.target r start]; exact face)
    exact ⟨B,fun _ => use.symm ▸ no⟩
  exact ⟨A,fun a b => bad ⟨a,b⟩⟩

/-- Produce a preliminary solution ignoring g. Either the partner has
an unlinked choice with controlled outer positions, or none of its
nearby links have the postponed cycle as their target. -/
theorem interim (s : ¬b.Dense d) (wide : b.Five (b.own g) → ¬b.Five d)
    (o : b.Outside ban) (bg : ban g) :
    ∃ f, b.Solution f ∧
      (∀ c, ¬b.SetAside c → c ≠ b.own g → b.Avoids ban (f c)) ∧
      ((b.Plain (f d) ∧ (b.Five (b.own g) → ¬ b.Both (f d) (b.own g))) ∨
        (∀ p, b.Near (f d) p → ¬b.LinkTo p (b.own g))) := by
  obtain ⟨A,wideE⟩ := h.aim r s wide
  obtain ⟨P,_,choice⟩ := A.policy_choice r
  obtain ⟨R⟩ := b.requests r
  let other := fun p => ban p ∧ p ≠ g
  have small : b.Outside other :=
    ⟨fun h => o.clean h.1,fun h => o.next h.1,fun u v => o.unique u.1 v.1⟩
  have safe : ∀ c, b.Forced c → b.Avoids other (P.f c) := by
    intro c fc p hp bad
    have top : b.rk p = 2 := (congrArg b.rank ((b.hit_own hp).trans (P.own c fc))).trans
      (b.forced_top r fc)
    exact bad.2 (o.unique bad.1 bg (top.trans (h.top r).symm))
  obtain ⟨f,sol,avoid,pin⟩ := (small.limits r P R safe).pinned r
  refine ⟨f,sol,?_,?_⟩
  · intro c wc diff p hit bp
    have op := (b.hit_own hit).trans (sol.correct _ wc).1
    exact avoid _ (op ▸ o.sparse bp) _ hit ⟨bp,fun eq => diff (op.symm.trans (congrArg _ eq))⟩
  have fd := h.partner r s
  rw [pin d fd]
  rcases choice d with eq|⟨adj,_,target⟩
  · rw [eq]
    exact .inl ⟨(A.early _ fd).plain,wideE⟩
  right
  rintro p hp ⟨q,pq,oq⟩
  have eq := (target _ _ hp pq).symm.trans oq
  have ns := adj.2.2.2.2.2.1
  have fg := adj.2.1
  rw [eq] at ns fg
  apply ns
  intro u hu
  exact (h.quiet r ((b.hit_own hu).trans (A.early _ fg).own)).2

end Gap
end Selection.Board
