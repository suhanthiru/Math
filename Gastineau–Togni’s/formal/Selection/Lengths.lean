import Selection.Gap

/-! Distinguish pentagons from the longer cycles. We use only the
first six positions, so no cardinality theory is needed. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {p x y z g : V} {c d : C}

def Five (b : Board V C) (c : C) := ∀ t, b.own t = c → walk b.next 5 t = t

theorem five_of (b : Board V C) (x : V) (h : walk b.next 5 x = x) : b.Five (b.own x) := by
  intro p hp
  apply b.forward (fun t => walk b.next 5 t = t) hp.symm h
  intro t _ a
  exact congrArg b.next a

theorem walk_6 (b : Board V C) (p : V) (long : b.next (b.next (b.next p)) ≠ p) :
    walk b.next 6 p ≠ p := by
  intro eq
  obtain ⟨k,h⟩ := b.odd p
  have six : ∀ j, walk b.next (6*j) p = p := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ,walk_add,ih]
      exact eq
  by_cases h0 : k%3 = 0
  · rw [show 2*k+1=6*(k/3)+1 by omega,walk_add,six] at h
    exact b.len1 _ h
  by_cases h1 : k%3 = 1
  · rw [show 2*k+1=6*(k/3)+3 by omega,walk_add,six] at h
    exact long h
  rw [show 2*k+1=6*(k/3)+5 by omega,walk_add,six] at h
  exact b.len1 p ((congrArg b.next h).symm.trans eq)

theorem short_inj (b : Board V C) (hp : b.own p = c) (nf : ¬ b.Five c)
    (long : b.next (b.next (b.next p)) ≠ p) {i j : Nat} (hi : i ≤ 6) (hj : j ≤ 6)
    (eq : walk b.next i p = walk b.next j p) : i = j := by
  have six := b.walk_6 p long
  have five : walk b.next 5 p ≠ p := fun h => nf (hp ▸ b.five_of _ h)
  have four := b.nx4 p
  have aux : ∀ u v : Nat, u ≤ v → v ≤ 6 → walk b.next u p = walk b.next v p → u = v := by
    intro u v le bound same
    have st : walk b.next (v-u) p = p := by
      have ht : walk b.next (v-u+u) p = walk b.next u p := by
        rw [Nat.sub_add_cancel le]; exact same.symm
      rw [walk_add] at ht
      generalize v-u = a at *
      clear same
      suffices ∀ k, walk b.next k (walk b.next a p) = walk b.next k p → walk b.next a p = p from
        this u ht
      intro k
      induction k with
      | zero => exact id
      | succ k ih => exact fun h => ih (b.next_inj h)
    have values : v-u = 0 ∨ v-u = 1 ∨ v-u = 2 ∨ v-u = 3 ∨ v-u = 4 ∨ v-u = 5 ∨ v-u = 6 := by omega
    rcases values with z|z|z|z|z|z|z
    · omega
    all_goals rw [z] at st
    · exact False.elim (b.len1 _ st)
    · exact False.elim (b.len2 _ st)
    · exact False.elim (long st)
    · exact False.elim (four st)
    · exact False.elim (five st)
    · exact False.elim (six st)
  exact (Nat.le_total i j).elim (fun le => aux _ _ le hj eq)
    (fun le => (aux _ _ le hi eq.symm).symm)

theorem Five.all (h : b.Five c) (op : b.own p = c) (ox : b.own x = c) :
    x = p ∨ x = b.next p ∨ x = b.next (b.next p) ∨
    x = b.prev (b.prev p) ∨ x = b.prev p := by
  have stop : b.next (b.next (b.next p)) = b.prev (b.prev p) := by
    apply b.next_inj
    apply b.next_inj
    rw [b.np,b.np]
    exact h _ op
  apply b.forward (fun t => t = p ∨ t = b.next p ∨ t = b.next (b.next p) ∨
    t = b.prev (b.prev p) ∨ t = b.prev p) (op.trans ox.symm) (.inl rfl)
  rintro t _ (rfl|rfl|rfl|rfl|rfl) <;> simp [stop]

theorem Five.adj (h : b.Five (b.own p)) :
    b.Adj (b.next (b.next p)) (b.prev (b.prev p)) := by
  left
  apply b.next_inj
  apply b.next_inj
  rw [b.np,b.np]
  exact h p rfl

theorem Gap.ne3 (h : b.Gap g d) :
    b.next (b.next (b.next g)) ≠ g := by
  intro eq
  exact (h.flank (.inr eq)).1 h.plus.linked

theorem Gap.five_links (h : b.Gap g d) (five : b.Five (b.own g))
    (ox : b.own x = b.own g) (l : b.Linked x) :
    x = b.next (b.next g) ∨ x = b.prev (b.prev g) := by
  rcases five.all rfl ox with k|k|k|k|k
  · exact False.elim (h.clean.1 (k ▸ l))
  · exact False.elim ((h.flank (b.adj_next _)).1 (k ▸ l))
  · exact .inl k
  · exact .inr k
  · exact False.elim ((h.flank (b.adj_sym (b.adj_prev _))).1 (k ▸ l))

theorem Gap.few (h : b.Gap g d) (r : b.Rules) (five : b.Five (b.own g)) :
    Small (fun p => b.LinkTo p (b.own g)) := by
  obtain ⟨u,pu,_⟩ := h.plus
  obtain ⟨v,qv,_⟩ := h.minus
  apply small_fiber (x := u) (y := v)
  rintro t ⟨w,tw,ow⟩
  have wt := r.link_sym tw
  rcases h.five_links five ow ⟨_,wt⟩ with eq|eq
  · exact .inl (r.link_fun (eq ▸ wt) pu)
  exact .inr (r.link_fun (eq ▸ wt) qv)

end Selection.Board
