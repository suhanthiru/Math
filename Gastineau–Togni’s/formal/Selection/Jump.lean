import Selection.Attach

/-! When the second cycle is isolated, choose jointly on the two
cycles. Four consecutive usable positions suffice on a long partner. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {g x y e z : V} {d : C}

theorem jump (r : b.Rules) (l : b.Linked z) (nf : ¬ b.Five (b.own z)) (y : V) :
    ∃ t, b.own t = b.own z ∧ ¬ b.Near t z ∧
      ∀ p, b.Hit t p → ¬ b.link p y := by
  let f := fun i => walk b.next i z
  have long := r.len3 (.inl l)
  have sep : ∀ i j : Nat, i ≤ 6 → j ≤ 6 → i ≠ j → f i ≠ f j :=
    fun i j hi hj ne eq => ne (b.short_inj rfl nf long hi hj eq)
  have low : ¬b.Near (f 2) z := by
    rintro ((k|k)|k|k)
    · exact sep 0 2 (by decide) (by decide) (by decide) k
    · exact sep 0 3 (by decide) (by decide) (by decide) k
    · have eq : b.prev (f 2) = f 1 := b.pn _
      exact sep 0 1 (by decide) (by decide) (by decide) (k.trans eq)
    exact sep 0 4 (by decide) (by decide) (by decide) k
  have high : ¬b.Near (f 4) z := by
    rintro ((k|k)|k|k)
    · exact sep 0 4 (by decide) (by decide) (by decide) k
    · exact sep 0 5 (by decide) (by decide) (by decide) k
    · have eq : b.prev (f 4) = f 3 := b.pn _
      exact sep 0 3 (by decide) (by decide) (by decide) (k.trans eq)
    exact sep 0 6 (by decide) (by decide) (by decide) k
  by_cases hit : ∃ p, b.Hit (f 2) p ∧ b.link p y
  · refine ⟨_,b.walk_own 4 z,high,?_⟩
    obtain ⟨p,hp,py⟩ := hit
    intro q hq qy
    have eq := r.link_fun (r.link_sym py) (r.link_sym qy)
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · exact sep 2 4 (by decide) (by decide) (by decide) eq
    · exact sep 2 5 (by decide) (by decide) (by decide) eq
    · exact sep 3 4 (by decide) (by decide) (by decide) eq
    exact sep 3 5 (by decide) (by decide) (by decide) eq
  exact ⟨_,b.walk_own 2 z,low,fun p hp py => hit ⟨p,hp,py⟩⟩

def Compatible (b : Board V C) (g : V) (d : C) :=
  ∃ s t, b.own s = b.own g ∧ b.own t = d ∧ ¬b.Hit s g ∧ ¬b.Conflict s t

theorem Gap.long_partner (h : b.Gap g d) (r : b.Rules) (nf : ¬b.Five d) :
    b.Compatible g d := by
  obtain ⟨z,l,oz⟩ := h.plus
  obtain ⟨t,ot,off,avoid⟩ := jump r (show b.Linked z from ⟨_,r.link_sym l⟩)
    (oz.symm ▸ nf) (b.next (b.next (b.next g)))
  have clean := h.flank (b.adj_next g)
  have one : g ≠ b.next g := (b.len1 _).symm
  have two : g ≠ b.next (b.next g) := (b.len2 _).symm
  refine ⟨b.next g,t,b.onext _,ot.trans oz,fun k => k.elim one two,?_⟩
  rintro (⟨p,q,hp,pq,hq⟩ | ⟨p,q,hp,pq,hq⟩ | ⟨p,q,hp,pq,_⟩)
  · rcases hp with rfl | rfl
    · exact clean.1 ⟨_,pq⟩
    exact off (r.link_fun pq l ▸ hq)
  · rcases hq with (rfl|rfl)|a|rfl
    · exact clean.1 ⟨_,r.link_sym pq⟩
    · exact off (.inl (r.link_fun l (r.link_sym pq) ▸ hp))
    · rw [b.pn] at a
      exact h.clean.1 ⟨_,a ▸ r.link_sym pq⟩
    exact avoid _ hp pq
  exact (h.quiet r ((b.hit_own hp).trans (b.onext _))).2 ⟨_,pq⟩

/-- The two linked pairs cannot be adjacent in both polygons. -/
def NoSquare (b : Board V C) :=
  ∀ ⦃x y u v⦄, b.link x u → b.link y v → b.Adj x y → ¬ b.Adj u v

def Isolated (b : Board V C) (c d : C) :=
  ∀ p, b.own p = c → (¬b.mark p ∧ ¬b.Shared p) ∧
    ∀ q, b.link p q → b.own q = d

theorem pent_cover (h : b.Five (b.own x)) (oy : b.own y = b.own x)
    (ne : x ≠ y) (adj : ¬b.Adj x y) (oz : b.own z = b.own x) :
    z = x ∨ z = y ∨ b.Adj x z ∨ b.Adj y z := by
  rcases h.all rfl oz with rfl|rfl|a|a|rfl
  · exact .inl rfl
  · exact .inr (.inr (.inl (b.adj_next _)))
  · subst z
    rcases h.all rfl oy with rfl|rfl|rfl|rfl|rfl
    · contradiction
    · exact False.elim (adj (b.adj_next _))
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (b.adj_sym h.adj)))
    exact False.elim (adj (b.adj_sym (b.adj_prev _)))
  · subst z
    rcases h.all rfl oy with rfl|rfl|rfl|rfl|rfl
    · contradiction
    · exact False.elim (adj (b.adj_next _))
    · exact .inr (.inr (.inr h.adj))
    · exact .inr (.inl rfl)
    exact False.elim (adj (b.adj_sym (b.adj_prev _)))
  exact .inr (.inr (.inl (b.adj_sym (b.adj_prev _))))

theorem Gap.isolated (h : b.Gap g d) (r : b.Rules) : b.Isolated (b.own g) d :=
  fun _ op => ⟨h.quiet r op,fun _ => h.targets r op⟩

theorem Gap.pentagon (h : b.Gap g d) (r : b.Rules) (sq : b.NoSquare)
    (a : b.Five (b.own g)) (k : b.Five d) : b.Isolated d (b.own g) := by
  obtain ⟨u,pu,ou⟩ := h.plus
  obtain ⟨v,qv,ov⟩ := h.minus
  have no := sq pu qv a.adj
  have ne : u ≠ v := by
    rintro rfl
    exact b.adj_diff a.adj (r.link_fun (r.link_sym pu) (r.link_sym qv))
  intro p op
  have loc : b.LinkTo p (b.own g) ∨ ∃ z, b.Adj z p ∧ b.LinkTo z (b.own g) := by
    have cu : b.LinkTo u (b.own g) := ⟨_,r.link_sym pu,by simp⟩
    have cv : b.LinkTo v (b.own g) := ⟨_,r.link_sym qv,by simp⟩
    rcases pent_cover (ou.symm ▸ k) (ov.trans ou.symm) ne no (op.trans ou.symm)
        with rfl|rfl|adj|adj
    · exact .inl cu
    · exact .inl cv
    · exact .inr ⟨_,adj,cu⟩
    exact .inr ⟨_,adj,cv⟩
  rcases loc with l|⟨z,adj,l⟩
  · refine ⟨⟨fun m => r.mark_free m l.linked,fun s => (r.shared_free s).1 l.linked⟩,?_⟩
    obtain ⟨t,pt,ot⟩ := l
    exact fun _ pq => (congrArg _ (r.link_fun pq pt)).trans ot
  · refine ⟨⟨fun m => (r.mark_adj (b.adj_sym adj) m).1 l.linked,r.link_adj adj l.linked⟩,?_⟩
    obtain ⟨t,zt,ot⟩ := l
    exact fun _ pq => (r.target (.inl adj) zt pq).symm.trans ot

theorem Gap.dense (h : b.Gap g d) (r : b.Rules) (de : b.Dense d) : b.Isolated d (b.own g) := by
  obtain ⟨_,quiet,c,_,all⟩ := b.dense_info r de
  obtain ⟨u,pu,ou⟩ := h.plus
  have eq : b.own g = c := by simpa using all _ _ ou (r.link_sym pu)
  exact fun p op => ⟨(quiet p op).symm,fun q pq => (all _ _ op pq).trans eq.symm⟩

end Selection.Board
