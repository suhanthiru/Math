import Network.Slide

/-! Moving a hole up to first contact forces disjointness. -/
namespace Network.Net

variable {V E C : Type} {G : Net V E} {S T : G.State C} {R Q : G.Ring}
  {k l : C} {a b : Hue} {i : R.Pos}

namespace Runs

/-- A change away from all arcs of Q preserves that ring provided
spokes can only keep their color or become blank. -/
theorem keep {f g : Paint E} {e : E} (h : Runs Q f e a)
    (arcs : ∀ j, g (Q.arc j) = f (Q.arc j))
    (spokes : ∀ j, g (Q.spoke j) = none ∨ g (Q.spoke j) = f (Q.spoke j)) :
    Runs Q g e a := by
  refine ⟨h.has,?_,?_,?_,?_⟩
  · obtain ⟨j,hj⟩ := h.has
    rw [←hj,arcs,hj,h.blank]
  · intro j
    rw [arcs]
    exact h.only j
  · intro j
    rw [arcs]
    exact h.avoid j
  · intro j
    rcases spokes j with hj | hj
    · exact .inl hj
    · rw [hj]
      exact h.outside j

theorem stay (q : Runs Q S.f (S.hole l) b) (ne : k ≠ l)
    (gap : R.arc i = S.hole k) (new : T.hole k = R.arc (R.next i))
    (still : T.hole l = S.hole l)
    (same : ∀ e, e ≠ R.arc i → e ≠ R.arc (R.next i) → T.f e = S.f e) :
    Runs Q T.f (T.hole l) b := by
  rw [still]
  apply q.keep
  · intro j
    apply same
    · intro he
      exact q.untouched ne j ((he.trans gap) ▸ (Q.join j).left)
    · intro he
      have on' := Q.has_on (show Q.Has (R.arc (R.next i)) from ⟨j,he⟩) (R.join (R.next i)).left
      obtain ⟨u,hu⟩ := on'
      have hj := (R.join i).right
      rw [gap,←hu] at hj
      exact q.untouched ne u hj
  · intro j
    have diff : Q.spoke j ≠ R.arc i :=
      fun h => q.untouched ne j ((h.trans gap) ▸ (Q.star j).r)
    by_cases eq : Q.spoke j = R.arc (R.next i)
    · left
      rw [eq,←new,T.uncolored]
    · exact .inr (same _ diff eq)

theorem disjoint (r : Runs R S.f (S.hole k) a) (q : Runs Q S.f (S.hole l) b)
    (ne : k ≠ l) (i : R.Pos) (j : Q.Pos) : R.v i ≠ Q.v j := by
  obtain ⟨u,gu⟩ := r.has
  let P := fun p => ∃ T : G.State C, Runs R T.f (T.hole k) a ∧
    T.hole k = R.arc p ∧ Runs Q T.f (T.hole l) b
  have init : P u := ⟨S,r,gu.symm,q⟩
  have step : ∀ p, P p → P (R.next p) := by
    rintro p ⟨U,ur,hu,uq⟩
    obtain ⟨T,tr,t,other,same,_⟩ := ur.slide hu.symm
    exact ⟨T,tr,t,uq.stay ne hu.symm t (other _ ne.symm) same⟩
  obtain ⟨T,_,t,tq⟩ := R.propagate P u init step i
  intro eq
  have hj := (R.join i).left
  rw [eq,←t] at hj
  exact tq.untouched ne j hj

theorem unaltered (r : Runs R S.f (S.hole k) a) (q : Runs Q S.f (S.hole l) b)
    (ne : k ≠ l) (still : T.hole l = S.hole l)
    (same : ∀ e, ¬ R.Has e → T.f e = S.f e) :
    Runs Q T.f (T.hole l) b := by
  have aux : ∀ j e, G.I (Q.v j) e → T.f e = S.f e := by
    intro j e ie
    apply same
    intro h
    obtain ⟨i,eq⟩ := R.has_on h ie
    exact r.disjoint q ne i j eq
  rw [still]
  exact q.keep (fun j => aux j _ (Q.join j).left)
    (fun j => .inr (aux j _ (Q.star j).r))

#print axioms disjoint
end Runs

/-- Labelled collection of alternating cycles. -/
structure Family (S : G.State C) where
  ring : C → G.Ring
  hue : C → Hue
  runs : ∀ k, Runs (ring k) S.f (S.hole k) (hue k)

theorem State.family (S : G.State C) : Nonempty (Family S) := by
  let R := fun k => Classical.choose (S.ring k)
  have aux := fun k => Classical.choose_spec (S.ring k)
  exact ⟨R,fun k => Classical.choose (aux k),fun k => Classical.choose_spec (aux k)⟩

namespace Family

variable (A : Family S)

structure Prepared (T : G.State C) : Prop where
  runs : ∀ k, Runs (A.ring k) T.f (T.hole k) (A.hue k)
  external : ∀ e, (∀ k, ¬(A.ring k).Has e) → T.f e = S.f e

theorem initial : A.Prepared S := ⟨A.runs,fun _ _ => rfl⟩

theorem Prepared.advance {A : Family S} (pt : A.Prepared T) {U : G.State C}
    (k : C) (new : Runs (A.ring k) U.f (U.hole k) (A.hue k))
    (other : ∀ l, l ≠ k → U.hole l = T.hole l)
    (same : ∀ e, ¬ (A.ring k).Has e → U.f e = T.f e) : A.Prepared U := by
  refine ⟨?_,fun e h => (same _ (h k)).trans (pt.external e h)⟩
  intro l
  by_cases eq : l = k
  · subst l
    exact new
  · exact (pt.runs k).unaltered (pt.runs l) (Ne.symm eq) (other l eq) same

theorem Prepared.rotate {A : Family S} (pt : A.Prepared T) (k : C)
    (i : (A.ring k).Pos) :
    ∃ U : G.State C, A.Prepared U ∧ U.hole k = (A.ring k).arc i ∧
      (∀ l, l ≠ k → U.hole l = T.hole l) ∧
      (∀ e, ¬ (A.ring k).Has e → U.f e = T.f e) := by
  obtain ⟨U,r,h,other,same⟩ := (pt.runs k).rotate i
  exact ⟨U,pt.advance k r other same,h,other,same⟩

end Family
end Network.Net
