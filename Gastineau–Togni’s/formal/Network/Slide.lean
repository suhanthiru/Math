import Network.Alternating

/-! One step of a rotation. Only the old and the new blank edge change. -/
namespace Network.Net

open Hue
variable {V E C : Type} {G : Net V E} {S T : G.State C} {R : G.Ring}
  {k : C} {a b c : Hue} {i : R.Pos}

namespace State
variable (S : G.State C)

/-- Replace the hole with index k. All other hole labels remain in place. -/
theorem move (k : C) (d : E) (g : Paint E) (pf : G.Proper g)
    (old : g (S.hole k) ≠ none) (same : ∀ e, e ≠ S.hole k → e ≠ d → g e = S.f e) :
    ∃ T : G.State C, T.f = g ∧ T.hole k = d ∧ ∀ j, j ≠ k → T.hole j = S.hole j := by
  classical
  let t := fun j => if j = k then d else S.hole j
  have cov : Covers g t := by
    intro e h
    by_cases ed : e = d
    · exact ⟨k,by simp [t,ed]⟩
    have ne : e ≠ S.hole k := fun he => old (he ▸ h)
    rw [same _ ne ed] at h
    obtain ⟨j,hj⟩ := S.covers e h
    have jk : j ≠ k := fun he => ne ((congrArg S.hole he).symm.trans hj).symm
    exact ⟨j,by simp [t,jk,hj]⟩
  exact ⟨⟨g,t,S.opt,pf,cov⟩,rfl,if_pos rfl,fun _ h => if_neg h⟩

end State

namespace Runs

theorem profile (run : Runs R S.f (S.hole k) a) (gap : R.arc i = S.hole k) :
    ∃ b c, Tri a b c ∧ S.f (R.arc (R.prev i)) = some b ∧
      S.f (R.arc (R.next i)) = some c ∧
      G.Missing S.f (R.v i) c ∧ G.Missing S.f (R.v (R.next i)) b := by
  have st := R.star i
  have st' := R.star (R.next i)
  rw [R.pn] at st'
  have h : S.f (R.arc i) = none := by rw [gap,run.blank]
  obtain ⟨b,prev⟩ := S.no_other st.m st.l h st.lm.symm
  have ab : a ≠ b := fun he => run.avoid _ (he.symm ▸ prev)
  let c := third a b
  have tri : Tri a b c := complete ab
  have miss : G.Missing S.f (R.v i) c := by
    apply st.missing
    · simp [prev,tri.2.2]
    · simp [h]
    · rcases run.outside i with hs | hs <;> simp [hs,tri.2.1]
  obtain ⟨e,ie,he⟩ := S.other_uses h (R.join i) miss
  have e2 : e = R.arc (R.next i) := by
    rcases st'.all _ ie with heq | heq | heq
    · rw [heq,h] at he
      contradiction
    · exact heq
    · rw [heq] at he
      rcases run.outside (R.next i) with hs | hs
      · rw [hs] at he
        contradiction
      · exact False.elim (tri.2.1 (Option.some.inj (hs.symm.trans he)))
  subst e
  refine ⟨b,c,tri,prev,he,miss,?_⟩
  apply st'.missing
  · simp [h]
  · simp [he,tri.2.2.symm]
  · rcases run.outside (R.next i) with hs | hs <;> simp [hs,ab]

theorem slide (run : Runs R S.f (S.hole k) a) (gap : R.arc i = S.hole k) :
    ∃ T : G.State C, Runs R T.f (T.hole k) a ∧ T.hole k = R.arc (R.next i) ∧
      (∀ j, j ≠ k → T.hole j = S.hole j) ∧
      (∀ e, e ≠ R.arc i → e ≠ R.arc (R.next i) → T.f e = S.f e) ∧
      T.f (R.arc i) = S.f (R.arc (R.next i)) := by
  obtain ⟨b,c,tri,_,col,mx,_⟩ := run.profile gap
  let u := R.arc i
  let d := R.arc (R.next i)
  let g := put (put S.f d none) u (some c)
  have du : d ≠ u := fun he => R.next_ne i (R.arc_inj he)
  have gu : g u = some c := put_at _ _ _
  have gd : g d = none := (put_off du _ _).trans (put_at _ _ _)
  have same : ∀ e, e ≠ u → e ≠ d → g e = S.f e :=
    fun _ h1 h2 => (put_off h1 _ _).trans (put_off h2 _ _)
  have pf : G.Proper g := by
    apply Proper.put_some (Proper.put_none S.proper d)
    intro v iv e ie _ he
    have ed : e ≠ d := by
      intro eq
      rw [eq,put_at] at he
      contradiction
    rw [put_off ed] at he
    rcases (R.join i).all iv with eq | eq
    · exact mx _ (eq ▸ ie) he
    · exact ed (S.proper (eq ▸ ie) (R.join (R.next i)).left he col)
  have gap' : u = S.hole k := gap
  have old : g (S.hole k) ≠ none := by rw [←gap',gu]; simp
  obtain ⟨T,fT,hT,rest⟩ := S.move k d g pf old (by rw [←gap']; exact same)
  refine ⟨T,?_,hT,rest,?_,?_⟩
  · rw [hT,fT]
    refine ⟨⟨R.next i,rfl⟩,gd,?_,?_,?_⟩
    · intro l he
      by_cases eq : R.arc l = d
      · exact eq
      have ne : R.arc l ≠ u := by
        intro eq'
        rw [eq',gu] at he
        contradiction
      rw [same _ ne eq] at he
      exact False.elim (ne ((run.only _ he).trans gap.symm))
    · intro l
      by_cases eq : R.arc l = u
      · rw [eq,gu]
        simp [tri.2.1.symm]
      by_cases ed : R.arc l = d
      · rw [ed,gd]
        simp
      rw [same _ eq ed]
      exact run.avoid _
    · intro l
      have nu : R.spoke l ≠ u := fun h => R.not_arc l ⟨i,h.symm⟩
      have nd : R.spoke l ≠ d := fun h => R.not_arc l ⟨R.next i,h.symm⟩
      rw [same _ nu nd]
      exact run.outside _
  · rw [fT]
    exact same
  · rw [fT,col]
    exact gu

/-- Any edge of the ring can be made the defect. -/
theorem rotate (run : Runs R S.f (S.hole k) a) (j : R.Pos) :
    ∃ T : G.State C, Runs R T.f (T.hole k) a ∧ T.hole k = R.arc j ∧
      (∀ l, l ≠ k → T.hole l = S.hole l) ∧ (∀ e, ¬ R.Has e → T.f e = S.f e) := by
  obtain ⟨i,gap⟩ := run.has
  let P := fun j => ∃ T : G.State C, Runs R T.f (T.hole k) a ∧ T.hole k = R.arc j ∧
      (∀ l, l ≠ k → T.hole l = S.hole l) ∧ (∀ e, ¬ R.Has e → T.f e = S.f e)
  apply R.propagate P i ⟨S,run,gap.symm,fun _ _ => rfl,fun _ _ => rfl⟩ _ j
  rintro l ⟨T,r,h,g,q⟩
  obtain ⟨U,t,u,other,same,_⟩ := r.slide h.symm
  refine ⟨U,t,u,fun m hn => (other m hn).trans (g m hn),?_⟩
  intro e he
  exact (same e (fun eq => he ⟨_,eq.symm⟩) (fun eq => he ⟨_,eq.symm⟩)).trans (q e he)

theorem untouched (run : Runs R S.f (S.hole k) a) {l : C} (ne : l ≠ k)
    (p : R.Pos) : ¬ G.I (R.v p) (S.hole l) := by
  intro il
  obtain ⟨T,_,gap,other,_⟩ := run.rotate p
  rw [←other l ne] at il
  have ip : G.I (R.v p) (T.hole k) := gap.symm ▸ (R.join p).left
  exact ne (T.injective (T.matching il ip (T.uncolored l) (T.uncolored k)))

theorem spoke_color (run : Runs R S.f (S.hole k) a) (i : R.Pos) :
    S.f (R.spoke i) = some a := by
  apply (run.outside i).resolve_left
  intro h
  obtain ⟨l,hl⟩ := S.covers _ h
  by_cases eq : l = k
  · subst l
    exact R.not_arc i (hl ▸ run.has)
  · exact run.untouched eq i (hl.symm ▸ (R.star i).r)

#print axioms spoke_color
end Runs
end Network.Net
