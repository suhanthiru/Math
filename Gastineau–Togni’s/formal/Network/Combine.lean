import Network.Free

/-!
Patching the isolated pairs. Among the minimum colorings with the
promised exterior conditions, minimize the number of defects that
are still too close to some other defect. A repair cannot create any
and removes at least two if any remain.
-/
namespace Network.Net
variable {V E C : Type} (G : Net V E) (f : Paint E)

def Bad (e : E) := f e = none ∧ ∃ d, f d = none ∧ e ≠ d ∧ ¬G.Far e d
noncomputable def badList (M : Catalog E) : List E := by
  classical exact M.all.filter fun e => decide (G.Bad f e)

variable {G f} {M : Catalog E} {e d : E} {x y : V} {h : Paint E}

theorem bad_mem : e ∈ G.badList f M ↔ G.Bad f e := by
  classical simp [badList,M.mem]

theorem clash (no : ¬G.Far e d) : ∃ x y, G.I x e ∧ G.I y d ∧ G.Close x y := by
  apply Classical.byContradiction
  exact fun h => no (fun a i b j p => h ⟨a,b,i,j,p⟩)

namespace Family
variable {S T : G.State C} {A : Family S} (L : A.Long)

structure Pending (M : Catalog E) (f : Paint E) : Prop where
  opt : G.Minimum M f
  pinned : G.Pinned S.f f
  safe : ∀ ⦃e⦄, f e = none → G.SafeEdge e
  pool : ∀ ⦃e x⦄, f e = none → G.I x e → ∃ k, (A.ring k).On x
  common : ∀ K : Duo L, G.Common K.area f
  remaining : ∀ ⦃e⦄, G.Bad f e → ∃ K : Duo L, G.Interior K.area e

variable {L}

theorem Pending.partner (p : Pending L M f) (K : Duo L) (t : G.Interior K.area e)
    (hd : f d = none) (no : ¬G.Far e d) : G.Interior K.area d := by
  obtain ⟨x,y,i,j,close⟩ := clash no
  obtain ⟨k,hy⟩ := p.pool hd j
  have iy := K.spread (t _ i) hy close
  exact Classical.byContradiction fun neg => by
    have u := p.common K iy j neg
    rw [hd] at u
    contradiction

theorem Long.pending (L : A.Long) (high : A.High) {f : Paint E} (mf : G.Minimum M f)
    (cost : M.cost S.f ≤ M.cost f) (idx : Catalog C)
    (pt : A.Prepared T)
    (safe : ∀ k, ¬L.layout.SetAside k → G.SafeEdge (T.hole k))
    (far : ∀ k l, k ≠ l → ¬L.layout.SetAside k → ¬L.layout.SetAside l →
      G.Far (T.hole k) (T.hole l)) : Pending L M T.f := by
  have size : M.cost T.f ≤ M.cost S.f := by
    have nd : (idx.all.map S.hole).Nodup :=
      List.Pairwise.map S.hole (fun _ _ h eq => h (S.injective eq)) idx.nodup
    have sub : idx.all.map S.hole ⊆ M.blanks S.f := by
      intro e h
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact M.blank.mpr (S.uncolored k)
    have sub' : M.blanks T.f ⊆ idx.all.map T.hole := by
      intro e h
      obtain ⟨k,hk⟩ := T.covers _ (M.blank.mp h)
      exact List.mem_map.mpr ⟨_,idx.mem k,hk⟩
    have le := (Lists.size nd sub).1
    have le' := (Lists.size (M.nodup_blanks _) sub').1
    rw [List.length_map] at le le'
    unfold Catalog.cost
    omega
  refine ⟨mf.same_cost T.proper (Nat.le_trans size cost),pt.pinned,?_,?_,fun K => K.common pt,?_⟩
  · intro e he
    obtain ⟨k,rfl⟩ := T.covers _ he
    by_cases work : L.layout.SetAside k
    · obtain ⟨K,h⟩ := L.duo high work
      exact fun _ i => K.site.good (K.interior h (pt.runs _).has _ i)
    exact safe _ work
  · intro e x he i
    obtain ⟨k,rfl⟩ := T.covers _ he
    exact ⟨k,(A.ring _).has_on (pt.runs _).has i⟩
  · rintro e ⟨he,d,hd,ne,no⟩
    obtain ⟨k,rfl⟩ := T.covers _ he
    obtain ⟨l,rfl⟩ := T.covers _ hd
    by_cases work : L.layout.SetAside k
    · obtain ⟨K,h⟩ := L.duo high work
      exact ⟨K,K.interior h (pt.runs _).has⟩
    have other : L.layout.SetAside l := Classical.byContradiction fun hn =>
      no (far k l (fun eq => ne (congrArg T.hole eq)) work hn)
    obtain ⟨K,h⟩ := L.duo high other
    obtain ⟨x,y,i,j,cl⟩ := clash no
    have t := K.spread (K.interior h (pt.runs _).has _ j) ((A.ring k).has_on (pt.runs _).has i) cl.rev
    have a : G.Interior K.area (T.hole k) := by
      apply Classical.byContradiction
      intro neg
      have u := K.common pt t i neg
      simp at u
    exact ⟨K,a⟩

theorem Long.start (L : A.Long) (high : A.High) {f : Paint E} (mf : G.Minimum M f)
    (cost : M.cost S.f ≤ M.cost f) (idx : Catalog C) :
    ∃ g, Pending L M g := by
  obtain ⟨T,pt,safe,far⟩ := L.selected high idx.all idx.mem
  exact ⟨_,L.pending high mf cost idx pt safe far⟩

namespace Pending
variable (p : Pending L M f) {K : Duo L}
include p

theorem after_bad (patch : G.Patch K.area f h 2) (bad : G.Bad h e) :
    ¬G.Interior K.area e ∧ G.Bad f e := by
  obtain ⟨he,d,hd,ne,no⟩ := bad
  by_cases t : G.Interior K.area e
  · by_cases r : G.Interior K.area d
    · exact False.elim (no (patch.far t he r hd ne))
    rw [patch.agree r] at hd
    exact False.elim (r (p.partner K t hd no))
  rw [patch.agree t] at he
  have r : ¬G.Interior K.area d := fun hd => t (p.partner K hd he (fun a => no a.rev))
  rw [patch.agree r] at hd
  exact ⟨t,he,d,hd,ne,no⟩

theorem repair (patch : G.Patch K.area f h 2) (bad : G.Bad f e)
    (t : G.Interior K.area e) : Pending L M h ∧
    (G.badList h M).length < (G.badList f M).length := by
  have bd := bad
  obtain ⟨he,d,hd,ne,no⟩ := bd
  have r := p.partner K t hd no
  have cost : M.cost h ≤ M.cost f := by
    suffices M.cost h + 2 ≤ M.cost f + 2 by omega
    refine patch.bound M [e,d] (by simp [ne]) ?_
    intro s hs
    simp at hs
    rcases hs with rfl|rfl <;> exact ⟨by assumption,by assumption⟩
  have pr := patch.proper_all (fun x _ => p.opt.1.atV x)
  have keep : G.Pinned f h := by
    intro x a ix leaf
    exact patch.agree (outer ix (fun r => (K.site.good r).1 leaf))
  refine ⟨⟨p.opt.same_cost pr cost,p.pinned.trans keep,?_,?_,?_,
    fun _ b => p.remaining (p.after_bad patch b).2⟩,?_⟩
  · intro a ha
    by_cases ra : G.Interior K.area a
    · exact patch.safe ra ha
    rw [patch.agree ra] at ha
    exact p.safe ha
  · intro a x ha ix
    by_cases ra : G.Interior K.area a
    · obtain ⟨q,_,rfl⟩ := ra _ ix
      exact ⟨_,A.on_node q⟩
    rw [patch.agree ra] at ha
    exact p.pool ha ix
  · intro J x a hx ix oa
    have outside : ¬G.Interior K.area a := by
      intro ra
      rw [K.identify J (ra _ ix) hx] at ra
      exact oa ra
    rw [patch.agree outside]
    exact p.common J hx ix oa
  · classical
    have nd : (G.badList h M).Nodup := M.nodup.sublist List.filter_sublist
    exact Lists.strict nd (fun _ u => bad_mem.mpr (p.after_bad patch (bad_mem.mp u)).2)
      (bad_mem.mpr bad) (fun u => (p.after_bad patch (bad_mem.mp u)).1 t)

end Pending

theorem Long.finish (L : A.Long) (high : A.High) (mf : G.Minimum M S.f) (idx : Catalog C)
    (all : ∀ K : Duo L, G.Patchable K.area) : G.Realized M S.f := by
  obtain ⟨u,pu⟩ := L.start high mf (Nat.le_refl _) idx
  obtain ⟨⟨g,pg⟩,best⟩ := minimize (fun v : {w // Pending L M w} =>
    (G.badList v.val M).length) ⟨u,pu⟩
  refine ⟨g,⟨pg.opt.1,?_⟩,pg.opt.2 _ mf.1,pg.pinned⟩
  intro e he x ix
  obtain ⟨a,b⟩ := pg.safe he x ix
  refine ⟨a,b,?_⟩
  intro d hd ne y iy close
  have bad : G.Bad g e := ⟨he,d,hd,ne,fun h => h _ ix _ iy close⟩
  obtain ⟨K,t⟩ := pg.remaining bad
  obtain ⟨h,patch⟩ := all K _ (pg.common K)
  obtain ⟨ph,smaller⟩ := pg.repair patch bad t
  exact Nat.not_le_of_lt smaller (best ⟨h,ph⟩)

#print axioms Long.finish
end Family
end Network.Net
