import Selection.Limited

/-! At a unique link to the requesting cycle, both directions give a
valid initial choice. Reversing it frees the blocked flank without
changing any target or request. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {p q u v x y e : V} {c d : C}

theorem Arrows.change (A : b.Arrows) (c : C) (h : b.Facing c (A.aim c) e) :
    ∃ B : b.Arrows, B.aim = A.aim ∧ B.first c = e := by
  classical
  let f := fun i => if i = c then e else A.first i
  have good : ∀ i, b.Forced i → b.Facing i (A.aim i) (f i) := by
    intro i fi
    unfold f
    split
    · rename_i eq
      exact eq.symm ▸ h
    · exact A.early i fi
  exact ⟨⟨A.aim,f,good,A.backup⟩,rfl,if_pos rfl⟩

theorem unique_free (r : b.Rules) (pq : b.link p q) (few : ¬b.Multi (b.own q))
    (close : b.Adj p x ∨ b.Two p x) (nx : x ≠ p) :
    ¬b.Linked x ∧ ¬b.mark x := by
  constructor
  · rintro ⟨v,xv⟩
    have diff : q ≠ v := fun eq =>
      nx (r.link_fun (r.link_sym xv) (eq ▸ r.link_sym pq : b.link v p))
    exact few ⟨q,v,rfl,(r.target close pq xv).symm,⟨_,r.link_sym pq⟩,⟨_,r.link_sym xv⟩,diff⟩
  · intro mark
    rcases close with h|h
    · exact (r.mark_adj (b.adj_sym h) mark).1 ⟨_,pq⟩
    exact (r.mark_two (b.two_sym h) mark).1 ⟨_,pq⟩

theorem unique_flip (r : b.Rules) (pq : b.link p q) (few : ¬b.Multi (b.own q))
    (t : V) : ∃ e, b.Facing (b.own p) (b.own q) e ∧ ¬b.Hit e t := by
  have both := fun {t} (close : b.Adj p t ∨ b.Two p t) => unique_free r pq few close
  have forward : b.Facing (b.own p) (b.own q) (b.next p) := by
    have adj := b.adj_next p
    have d := both (.inl adj) (b.len1 _)
    apply Facing.ofFirst
    exact ⟨b.onext _,⟨d.1,d.2,r.link_adj adj ⟨_,pq⟩⟩,both (.inr (b.two_next _)) (b.len2 _),
      .inr ⟨q,by simpa using pq,rfl⟩⟩
  have backward : b.Facing (b.own p) (b.own q) (b.prev (b.prev p)) := by
    have adj := b.adj_sym (b.adj_prev p)
    have u := both (.inl adj) (b.adj_diff adj).symm
    have two : b.Two p (b.prev (b.prev p)) := .inr (by simp)
    have v := both (.inr two) (fun he => b.len2 p ((congrArg (fun u => b.next (b.next u)) he).symm.trans (by simp)))
    refine ⟨by simp,?_,.inr ?_⟩
    · rintro _ (rfl|rfl)
      · exact v
      simpa using u
    · rw [b.np,b.np]
      exact ⟨⟨u.1,u.2,r.link_adj adj ⟨_,pq⟩⟩,.inr ⟨_,pq,rfl⟩⟩
  have not3 := r.len3 (x := p) (.inl ⟨q,pq⟩)
  by_cases hit : b.Hit (b.next p) t
  · refine ⟨_,backward,?_⟩
    rintro (t1 | t1)
    · have ht : b.next (b.next t) = p := by rw [t1]; simp
      rcases hit with rfl|rfl
      · exact not3 ht
      exact b.nx4 p ht
    · have ht : b.next t = p := by rw [t1]; simp
      rcases hit with rfl|rfl
      · exact b.len2 _ ht
      exact not3 ht
  exact ⟨_,forward,hit⟩

/-- The center at y belongs to a request from d. The neighboring x
is blocked by a fixed choice. Another policy frees both positions. -/
theorem Arrows.unblock (A : b.Arrows) (r : b.Rules) {P : b.Policy}
    (aim : P.a = A.aim) (adj : b.Adj x y) (bl : P.Block x)
    (de : b.Defer d) (ex : b.Exclusive d y) :
    ∃ Q : b.Policy, ¬Q.Block x ∧ ¬Q.Block y := by
  obtain ⟨c,sx⟩ := bl
  obtain ⟨v,yv,ov⟩ := ex.2.1
  obtain ⟨ns,xu,ou,ru⟩ := P.usage r sx
  have rv := (r.adj_types adj xu yv).symm.trans ru
  have ne : c ≠ d := fun eq => de.2.1 (eq ▸ sx.1)
  have ac := (P.force r adj sx yv ov rv ne).1
  have target := (congrFun aim c).symm.trans ac
  have wit := (P.witness c sx.1 ns).witness ns
  rw [ac] at wit
  obtain ⟨q,pq,oq⟩ := wit.resolve_left (fun h => ne h.2.symm)
  have few : ¬b.Multi d := (b.flexible_info ⟨by rw [←ov]; exact rv,de.1,de.2.1⟩).2
  obtain ⟨e,face,skip⟩ := unique_flip r pq (oq.symm ▸ few) (b.focus (P.f c))
  rw [b.back_own,P.own c sx.1,oq,←target] at face
  obtain ⟨B,ab,eb⟩ := A.change c face
  obtain ⟨Q,_,choice⟩ := B.policy_choice r
  have bc := (congrFun ab c).trans target
  have same : Q.f c = e := by
    rcases choice c with eq|⟨ad,_⟩
    · exact eq.trans eb
    exact False.elim (de.2.1 (bc ▸ ad.2.1))
  refine ⟨Q,?_,?_⟩
  · rintro ⟨i,fi,p,hp,xp⟩
    have eq := (b.binary r adj xu yv).1 _ xp
    have ic : i = c := (Q.own i fi).symm.trans ((b.hit_own hp).symm.trans
      ((congrArg b.own eq).trans ou))
    subst i
    exact skip (same ▸ eq ▸ hp)
  · rintro ⟨i,fi,p,hp,yp⟩
    have eq := (Q.own i fi).symm.trans ((b.hit_own hp).symm.trans (ex.2.2.1 p yp))
    exact de.2.1 (eq ▸ fi)

#print axioms Arrows.unblock
end Selection.Board
