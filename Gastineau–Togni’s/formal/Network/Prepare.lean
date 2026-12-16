import Network.Geometry

/-! Choose either order of the two alternating colors at a hole, preserving
all prepared data on the other rings. -/
namespace Network.Net
open Hue

variable {V E C : Type} {G : Net V E} {S T U : G.State C} {R : G.Ring}
  {k l : C} {x y z : V} {a b c : Hue} {e : E}

namespace State
variable (S : G.State C)

/-- Interchange on a closed collection of two-color components. -/
noncomputable def change {a b : Hue} {P : V → Prop} (cl : G.Closed S.f a b P) :
    G.State C where
  f := G.interchange S.f a b P
  hole := S.hole
  opt := S.opt
  proper := interchange_proper cl S.proper
  covers := fun e h => S.covers e (interchange_hole.mp h)

variable {S} {P : V → Prop}

theorem change_at (cl : G.Closed S.f a b P) (i : G.I x e) (h : P x) :
    (S.change cl).f e = (S.f e).map (swap a b) := interchange_in i h

theorem change_off (cl : G.Closed S.f a b P) (i : G.I x e) (h : ¬ P x) :
    (S.change cl).f e = S.f e := interchange_out cl i h

theorem change_miss (cl : G.Closed S.f a b P) (h : P x) (m : G.Missing S.f x c) :
    G.Missing (S.change cl).f x (swap a b c) := by
  intro d id he
  rw [change_at cl id h] at he
  apply m _ id
  simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap a b)) he

end State

namespace Runs

theorem closed (r : Runs R S.f (S.hole k) a) (t : Tri a b c) :
    G.Closed S.f b c R.On := by
  rintro x y hx ⟨e,j,he⟩
  have ne : S.f e ≠ some a := by
    rcases he with h | h <;> simp [h,t.1.symm,t.2.1.symm]
  exact (Ring.to_side r hx j ne).onR

theorem type_used (r : Runs R S.f (S.hole k) a) (on' : R.On x) : G.Uses S.f x a := by
  obtain ⟨i,rfl⟩ := on'
  exact ⟨_,(R.star i).r,r.spoke_color i⟩

theorem gap_side (r : Runs R S.f (S.hole k) a) (j : G.Join x (S.hole k) y) :
    R.Side x y := ⟨_,j,r.has⟩

theorem identify (r : Runs R S.f (S.hole k) a) (j : G.Join x (S.hole k) y)
    {d : Hue} (t : Tri d b c) (mx : G.Missing S.f x b)
    (my : G.Missing S.f y c) : a = d := by
  have h := r.gap_side j
  have ab : a ≠ b := fun eq => not_missing.mpr (r.type_used h.onL) (eq.symm ▸ mx)
  have ac : a ≠ c := fun eq => not_missing.mpr (r.type_used h.onR) (eq.symm ▸ my)
  exact (t.all a).resolve_right (fun h => h.elim ab ac)

theorem reverse (r : Runs R S.f (S.hole k) a) (t : Tri a b c) :
    Runs R (S.change (r.closed t)).f (S.hole k) a := by
  let cl := r.closed t
  refine ⟨r.has,(S.change cl).uncolored k,?_,?_,?_⟩
  · intro i h
    exact r.only i (interchange_hole.mp h)
  · intro i h
    rw [State.change_at cl (R.join i).left ⟨_,rfl⟩] at h
    apply r.avoid i
    simpa [Option.map_map,Function.comp_def,swap_fixed t.1 t.2.1] using
      congrArg (Option.map (swap b c)) h
  · intro i
    right
    rw [State.change_at cl (R.star i).r ⟨_,rfl⟩,r.spoke_color]
    simp [swap_fixed t.1 t.2.1]

theorem orders (r : Runs R S.f (S.hole k) a) (t : Tri a b c)
    (j : G.Join x (S.hole k) y) :
    (G.Missing S.f x b ∧ G.Missing S.f y c) ∨
    (G.Missing S.f x c ∧ G.Missing S.f y b) := by
  obtain ⟨u,mu⟩ := missing_at_hole j.left r.blank
  obtain ⟨v,mv⟩ := missing_at_hole j.right r.blank
  have s := r.gap_side j
  have ua : u ≠ a := fun h => not_missing.mpr (r.type_used s.onL) (h ▸ mu)
  have va : v ≠ a := fun h => not_missing.mpr (r.type_used s.onR) (h ▸ mv)
  have uv : u ≠ v := fun h => not_missing.mpr (S.other_uses r.blank j mu) (h.symm ▸ mv)
  have bu := (t.all u).resolve_left ua
  have bv := (t.all v).resolve_left va
  grind

end Runs

namespace Family
variable {A : Family S}

theorem Prepared.flipped (pt : A.Prepared T) (k : C) (t : Tri (A.hue k) b c) :
    ∃ U : G.State C, A.Prepared U ∧ U.hole = T.hole ∧
      (∀ x, (A.ring k).On x → ∀ e, G.I x e → U.f e = (T.f e).map (swap b c)) ∧
      ∀ e, ¬(A.ring k).Has e → U.f e = T.f e := by
  let r := pt.runs k
  let cl := r.closed t
  let H := T.change cl
  have on' : ∀ x, (A.ring k).On x → ∀ e, G.I x e → H.f e = (T.f e).map (swap b c) :=
    fun _ hx _ he => State.change_at cl he hx
  have off : ∀ e, ¬(A.ring k).Has e → H.f e = T.f e := by
    intro e he
    by_cases h : ∃ x, G.I x e ∧ (A.ring k).On x
    · obtain ⟨x,hx,ox⟩ := h
      obtain ⟨i,rfl⟩ := ox
      rw [on' _ ⟨i,rfl⟩ _ hx,(A.ring k).out_edge i hx he,r.spoke_color]
      simp [swap_fixed t.1 t.2.1]
    · exact if_neg h
  exact ⟨H,pt.advance k (r.reverse t) (fun _ _ => rfl) off,rfl,on',off⟩

theorem Prepared.orient (pt : A.Prepared T) (k : C) (t : Tri (A.hue k) b c)
    (j : G.Join x (T.hole k) y) :
    ∃ U : G.State C, A.Prepared U ∧ U.hole = T.hole ∧
      G.Missing U.f x b ∧ G.Missing U.f y c ∧ ∀ e, ¬(A.ring k).Has e → U.f e = T.f e := by
  rcases (pt.runs k).orders t j with ⟨mx,my⟩ | ⟨mx,my⟩
  · exact ⟨T,pt,rfl,mx,my,fun _ _ => rfl⟩
  obtain ⟨U,pu,holes,act,off⟩ := pt.flipped k t
  have side := (pt.runs k).gap_side j
  refine ⟨U,pu,holes,?_,?_,off⟩
  · intro e ie he
    rw [act _ side.onL _ ie] at he
    apply mx _ ie
    simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap b c)) he
  · intro e ie he
    rw [act _ side.onR _ ie] at he
    apply my _ ie
    simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap b c)) he

/-- Control on incidence colors and hole labels away from cycle k. -/
structure Away (A : Family S) (k : C) (T U : G.State C) : Prop where
  hole : ∀ l, l ≠ k → U.hole l = T.hole l
  edge : ∀ e, ¬(A.ring k).Has e → U.f e = T.f e

theorem Away.localEq (h : A.Away k T U) (ne : l ≠ k) (ox : (A.ring l).On x)
    (i : G.I x e) : U.f e = T.f e :=
  h.edge _ (fun used => ne (A.owner ox ((A.ring k).has_on used i)))

theorem Away.missing (h : A.Away k T U) (ne : l ≠ k) (ox : (A.ring l).On x)
    (m : G.Missing T.f x a) : G.Missing U.f x a := by
  intro e ie
  rw [h.localEq ne ox ie]
  exact m e ie

theorem Prepared.at_edge (pt : A.Prepared T) (k : C)
    (h : (A.ring k).Side x y) (t : Tri (A.hue k) b c) :
    ∃ U : G.State C, A.Prepared U ∧ G.Join x (U.hole k) y ∧
      G.Missing U.f x b ∧ G.Missing U.f y c ∧ A.Away k T U := by
  obtain ⟨e,j,⟨i,ie⟩⟩ := h
  obtain ⟨W,pw,gap,other,same⟩ := pt.rotate k i
  have jw : G.Join x (W.hole k) y := by rw [gap,ie]; exact j
  obtain ⟨U,pu,eq,mx,my,off⟩ := pw.orient k t jw
  refine ⟨U,pu,by rw [eq]; exact jw,mx,my,?_,?_⟩
  · rw [eq]
    exact other
  · exact fun d hd => (off d hd).trans (same d hd)

theorem Prepared.at_position (pt : A.Prepared T) (k : C)
    (h : (A.ring k).On x) (ab : A.hue k ≠ b) :
    ∃ U : G.State C, A.Prepared U ∧ G.I x (U.hole k) ∧
      G.Missing U.f x b ∧ A.Away k T U := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨U,pu,j,mx,_,off⟩ := pt.at_edge k ((A.ring k).side i) (complete ab)
  exact ⟨U,pu,j.left,mx,off⟩

#print axioms Prepared.at_edge
end Family
end Network.Net
