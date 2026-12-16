import Selection.Interim

/-! Exclude the specified position and at most two link mates.
A pentagon needs the sharper bound of one mate. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {g x y e : V} {d : C}

theorem walk_own (b : Board V C) (i : Nat) (p : V) :
    b.own (walk b.next i p) = b.own p := by
  induction i with
  | zero => rfl
  | succ i ih => exact (b.onext _).trans ih

theorem first_four (b : Board V C) (p : V)
    (long : b.next (b.next (b.next p)) ≠ p) {i j : Nat}
    (hi : i ≤ 4) (hj : j ≤ 4) (eq : walk b.next i p = walk b.next j p) : i = j := by
  have aux : ∀ k, k ≤ 4 → walk b.next k p = p → k = 0 := by
    intro k hk h
    have opts : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases opts with rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact False.elim (b.len1 _ h)
    · exact False.elim (b.len2 _ h)
    · exact False.elim (long h)
    · exact False.elim (b.nx4 _ h)
  have forward : ∀ u v : Nat, u ≤ v → v ≤ 4 →
      walk b.next u p = walk b.next v p → u = v := by
    intro u v le bound h
    have inj : ∀ k a b', walk b.next k a = walk b.next k b' → a = b' := by
      intro k
      induction k with
      | zero => exact fun _ _ h => h
      | succ k ih => exact fun _ _ t => ih _ _ (b.next_inj t)
    have same : walk b.next (v-u) p = p := by
      apply inj u
      rw [←walk_add,Nat.sub_add_cancel le]
      exact h.symm
    have := aux _ (by omega : v-u ≤ 4) same
    omega
  exact (Nat.le_total i j).elim (fun lt => forward _ _ lt hj eq)
    (fun lt => (forward _ _ lt hi eq.symm).symm)

theorem strip (b : Board V C) (p : V) (long : b.next (b.next (b.next p)) ≠ p)
    (P : V → Prop) (small : Small P)
    (one : b.Five (b.own p) → ∀ x y, P x → P y → b.own x = b.own p → b.own y = b.own p → x = y) :
    ∃ e, b.own e = b.own p ∧ ¬ b.Hit e p ∧ b.Avoids P e := by
  apply Classical.byContradiction
  intro fail
  have get : ∀ i, 0 < i → i ≤ 5 → (i > 3 → ¬ b.Five (b.own p)) →
      ∃ j, (j = i ∨ j = i+1) ∧ P (walk b.next j p) := by
    intro i pos hi large
    have skip : ¬ b.Hit (walk b.next i p) p := by
      have off : ∀ j, i ≤ j → j ≤ i+1 → p ≠ walk b.next j p := by
        intro j ij ji he
        have eq : walk b.next 0 p = walk b.next j p := he
        by_cases le : i ≤ 3
        · have := b.first_four p long (by decide) (by omega : j ≤ 4) eq
          omega
        have := b.short_inj (p := p) rfl (large (by omega)) long (by decide)
          (by omega : j ≤ 6) eq
        omega
      exact fun h => h.elim (off i (by omega) (by omega)) (off (i+1) (by omega) (by omega))
    apply Classical.byContradiction
    intro no
    refine fail ⟨_,b.walk_own i p,skip,?_⟩
    rintro u (rfl|rfl) bad
    · exact no ⟨i,.inl rfl,bad⟩
    exact no ⟨i+1,.inr rfl,bad⟩
  obtain ⟨i,hi,ai⟩ := get 1 (by decide) (by decide) (by omega)
  obtain ⟨j,hj,aj⟩ := get 3 (by decide) (by decide) (by omega)
  have diff : walk b.next i p ≠ walk b.next j p := by
    intro eq
    have := b.first_four p long (by omega : i ≤ 4) (by omega : j ≤ 4) eq
    omega
  have nf : ¬ b.Five (b.own p) :=
    fun t => diff (one t _ _ ai aj (b.walk_own i p) (b.walk_own j p))
  obtain ⟨k,hk,ak⟩ := get 5 (by decide) (by decide) (fun _ => nf)
  rcases (small _ _ _ ai aj ak).resolve_left diff with eq | eq
  · have := b.short_inj rfl nf long (by omega : i ≤ 6) (by omega : k ≤ 6) eq
    omega
  have := b.short_inj rfl nf long (by omega : j ≤ 6) (by omega : k ≤ 6) eq
  omega

namespace Gap
variable (h : b.Gap g d) (r : b.Rules)
include h r

theorem attach (e : V) (he : (b.Plain e ∧ (b.Five (b.own g) → ¬b.Both e (b.own g))) ∨
    (∀ p, b.Near e p → ¬b.LinkTo p (b.own g))) :
    ∃ t, b.own t = b.own g ∧ ¬ b.Hit t g ∧ ¬b.Conflict t e := by
  let P := fun x => ∃ y, b.link x y ∧ (y = b.prev e ∨ y = b.next (b.next e))
  have near : ∀ p, b.Near e p → b.LinkTo p (b.own g) →
      p = b.prev e ∨ p = b.next (b.next e) := by
    intro p np toD
    rcases he with f|avoid
    · exact np.resolve_left (fun hit => (f.1 p hit).1 toD.linked)
    exact False.elim (avoid p np toD)
  have one : b.Five (b.own g) → ∀ x y, P x → P y → b.own x = b.own g → b.own y = b.own g → x = y := by
    rintro five x y ⟨a,xa,ha⟩ ⟨u,yu,hu⟩ ox oy
    have no : ¬b.Both e (b.own g) := fun both => he.elim (fun t => t.2 five both)
      (fun t => t _ (.inr (.inl rfl)) both.1)
    rcases ha with rfl|rfl <;> rcases hu with rfl|rfl
    · exact r.link_fun (r.link_sym xa) (r.link_sym yu)
    · exact False.elim (no ⟨⟨_,r.link_sym xa,ox⟩,⟨_,r.link_sym yu,oy⟩⟩)
    · exact False.elim (no ⟨⟨_,r.link_sym yu,oy⟩,⟨_,r.link_sym xa,ox⟩⟩)
    exact r.link_fun (r.link_sym xa) (r.link_sym yu)
  obtain ⟨t,ot,ng,ok⟩ := b.strip g h.ne3 P (b.pullback r _ _) one
  refine ⟨t,ot,ng,?_⟩
  rintro (⟨p,q,hp,pq,hq⟩|⟨p,q,hp,pq,hq⟩|⟨p,q,hp,pq,_⟩)
  · exact ok _ hp ⟨q,pq,near _ hq ⟨_,r.link_sym pq,(b.hit_own hp).trans ot⟩⟩
  · exact he.elim (fun f => (f.1 _ hp).1 ⟨_,pq⟩)
      (fun f => f p (.inl hp) ⟨_,pq,(b.near_own hq).trans ot⟩)
  exact (h.quiet r ((b.hit_own hp).trans ot)).2 ⟨_,pq⟩

end Gap
end Selection.Board
