import Network.Triangle
import Network.Glue

/-! Lifting a solution through a triangle, and pushing a defective
triangle through the contraction at no increase in cost. -/
namespace Network.Net

open Hue
variable {V E : Type} {G : Net V E}
  {f : Paint E} {x : V} {e d s : E} {a b c : Hue}

def Allows (t : Option Hue) (a : Hue) := t = some a ∨ t = none

theorem Packing.other_color (p : G.Packing f) (i : G.I x e) (j : G.I x d)
    (ne : e ≠ d) (h : f e = none) : ∃ a, f d = some a := by
  cases hd : f d with
  | some a => exact ⟨_,rfl⟩
  | none => exact False.elim ((p.2 e h x i).2.2 _ hd ne _ j (.inl rfl))

theorem Star.extend (t : G.Star x e d s) (p : G.Packing f) :
    ∃ a b c, Tri a b c ∧ Allows (f e) a ∧ Allows (f d) b ∧ Allows (f s) c := by
  cases he : f e with
  | none =>
    obtain ⟨b,hb⟩ := p.other_color t.l t.m t.lm he
    obtain ⟨c,hc⟩ := p.other_color t.l t.r t.lr he
    have h := complete (p.1.diff t.m t.r t.mr hb hc)
    exact ⟨_,b,c,h.rotate.rotate,.inr rfl,.inl hb,.inl hc⟩
  | some a =>
    cases hd : f d with
    | none =>
      obtain ⟨c,hc⟩ := p.other_color t.m t.r t.mr hd
      have h := complete (p.1.diff t.l t.r t.lr he hc)
      exact ⟨a,_,c,h.flip,.inl rfl,.inr rfl,.inl hc⟩
    | some b =>
      have h := p.1.diff t.l t.m t.lm he hd
      cases hs : f s with
      | none => exact ⟨a,b,_,complete h,.inl rfl,.inl rfl,.inr rfl⟩
      | some c =>
        exact ⟨a,b,c,⟨h,p.1.diff t.l t.r t.lr he hs,p.1.diff t.m t.r t.mr hd hs⟩,
          .inl rfl,.inl rfl,.inl rfl⟩

theorem Star.allow (h : G.Star x e d s) (he : f e = some a) (hd : f d = some b)
    (hs : Allows (f s) c) (t : Tri a b c) : G.ProperAt f x := by
  intro l m z il im hl hm
  obtain ⟨ab,ac,bc⟩ := t
  have := h.all l il
  have := h.all m im
  unfold Allows at hs
  grind

namespace Triangle
variable (T : G.Triangle)

theorem leaf_out (leaf : G.Leaf x) : ¬T.region x := by
  rintro (rfl|rfl|rfl)
  · exact T.xs.not_leaf leaf
  · exact T.ys.not_leaf leaf
  · exact T.zs.not_leaf leaf

theorem lift_details (M : Catalog E) (p : T.reduced.Packing f) :
    ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f ∧ G.Pinned f g ∧
      ∀ d, g d = none → ¬G.Interior T.region d ∧ f d = none := by
  classical
  obtain ⟨a,b,c,tri,ha,hb,hc⟩ := T.tripod.star.extend p
  let g := fun e => if G.Interior T.region e then
    some (if e = T.a then a else if e = T.b then b else c) else f e
  have keep : ∀ ⦃e⦄, ¬G.Interior T.region e → g e = f e := fun _ h => if_neg h
  have ga : g T.a = some a := by simp [g,T.intA]
  have gb : g T.b = some b := by simp [g,T.intB,T.zs.lm.symm]
  have gc : g T.c = some c := by simp [g,T.intC,T.xs.lm.symm,T.ys.lm]
  have filled : ∀ ⦃e⦄, G.Interior T.region e → g e ≠ none := by
    intro e h
    simp [g,h]
  have P : G.Patch T.region f g 0 := by
    refine ⟨keep,?_,⟨[],Nat.le_refl _,fun _ h m => False.elim (filled h m)⟩,
      fun _ h m => False.elim (filled h m),fun _ _ h m => False.elim (filled h m)⟩
    rintro v (rfl|rfl|rfl)
    · exact T.xs.allow gb gc ((keep T.outP).symm ▸ ha) tri.rotate
    · exact T.ys.allow gc ga ((keep T.outQ).symm ▸ hb) tri.rotate.rotate
    · exact T.zs.allow ga gb ((keep T.outR).symm ▸ hc) tri
  refine ⟨g,T.fan.lift p P (fun _ _ h m => False.elim (filled h m)),P.increase M,?_,?_⟩
  · exact fun _ _ i leaf => keep (outer i (T.leaf_out leaf))
  intro d hd
  have out := fun i => filled (e := d) i hd
  exact ⟨out,(keep out).symm.trans hd⟩

theorem lift (M : Catalog E) (p : T.reduced.Packing f) :
    ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f ∧ G.Pinned f g := by
  obtain ⟨g,pg,le,pin,_⟩ := T.lift_details M p
  exact ⟨g,pg,le,pin⟩

/-- Projection after a switch on a link or at a shared center. Discard
the third arm, which cannot have a leaf at its far end. -/
theorem project_pinned (M : Catalog E) (pf : G.Proper f) (hole : f T.c = none)
    (hp : f T.p = some a) (hq : f T.q = some b) (ne : a ≠ b) (full : ¬G.Leaf T.w) :
    ∃ g, T.reduced.Proper g ∧ M.cost g ≤ M.cost f ∧ G.Pinned f g := by
  have lost : ∀ d ∈ [T.c], G.Interior T.region d ∧ f d = none := by
    simpa using And.intro T.intC hole
  have out : G.OutsideProper T.region f := fun x _ => pf.atV x
  obtain ⟨g,pg,le,same⟩ := T.fan.drop_arm M [T.c] (by simp) lost out
    (fun _ _ => id) (s := T.r) (fun _ h => h) hp hq ne
  refine ⟨g,pg,Nat.le_of_add_le_add_right le,?_⟩
  intro v e i leaf
  apply same e (outer i (T.leaf_out leaf))
  rintro rfl
  exact full (((T.zw.all i).resolve_left (fun h => T.leaf_out leaf (h.symm ▸ T.zR))) ▸ leaf)

/-- A defect is lost inside. The three arms start in the same color.
Separating the triangle before an interchange ensures that not all
three arms are on the same two-color path. -/
theorem push (M : Catalog E) (pf : G.Proper f) (hole : f e = none)
    (inside : G.Interior T.region e)
    (hp : f T.p = some a) (hq : f T.q = some a) (hr : f T.r = some a) :
    ∃ g, T.reduced.Proper g ∧ M.cost g ≤ M.cost f := by
  classical
  let b := if a = X then Y else X
  have ne : b ≠ a := by cases a <;> simp [b]
  let u := fun d => if G.Interior T.region d then none else f d
  have old : ∀ d t, u d = some t → f d = some t := by
    intro d t h
    unfold u at h
    split at h
    · contradiction
    · exact h
  have pu : G.Proper u := fun _ _ _ _ i j h k => pf i j (old _ _ h) (old _ _ k)
  have up : u T.p = some a := by simp [u,T.outP,hp]
  have uq : u T.q = some a := by simp [u,T.outQ,hq]
  have ur : u T.r = some a := by simp [u,T.outR,hr]
  have ua : u T.a = none := by simp [u,T.intA]
  have ub : u T.b = none := by simp [u,T.intB]
  have uc : u T.c = none := by simp [u,T.intC]
  have tipX : G.Tip u a b T.x :=
    .inr (T.xs.missing (by simp [ub]) (by simp [uc]) (by simp [up,ne.symm]))
  have tipY : G.Tip u a b T.y :=
    .inr (T.ys.missing (by simp [uc]) (by simp [ua]) (by simp [uq,ne.symm]))
  have tipZ : G.Tip u a b T.z :=
    .inr (T.zs.missing (by simp [ua]) (by simp [ub]) (by simp [ur,ne.symm]))
  let P := G.Reach u a b T.x
  let v := G.interchange u a b P
  have close : G.Closed u a b P := reach_closed _ _ _ _ _
  have pv : G.Proper v := interchange_proper close pu
  have vp : v T.p = some b := by
    unfold v
    rw [interchange_in T.xu.left (Reach.self _ _ _ _ _),up]
    simp
  have out : G.OutsideProper T.region v := fun x _ => pv.atV x
  have keep : ∀ d, ¬G.Interior T.region d → v d = none → f d = none := by
    intro d h m
    have hu : u d = none := interchange_hole.mp m
    simpa [u,h] using hu
  have lost : ∀ d ∈ [e], G.Interior T.region d ∧ f d = none := by
    simpa using And.intro inside hole
  by_cases y : P T.y
  · have z : ¬P T.z := fun h =>
      (two_tips pu y h tipX tipY tipZ T.xy.ne).elim T.zx.ne T.yz.ne.symm
    have vr : v T.r = some a := (interchange_out close T.zw.left z).trans ur
    have arms : ∀ t, T.fan.arm t → t = T.p ∨ t = T.r ∨ t = T.q := by
      intro t h
      exact h.imp_right Or.symm
    obtain ⟨g,pg,le,_⟩ := T.fan.drop_arm M [e] (by simp) lost out keep arms vp vr ne
    exact ⟨g,pg,Nat.le_of_add_le_add_right le⟩
  · have vq : v T.q = some a := (interchange_out close T.yv.left y).trans uq
    obtain ⟨g,pg,le,_⟩ := T.fan.drop_arm M [e] (by simp) lost out keep
      (s := T.r) (fun _ h => h) vp vq ne
    exact ⟨g,pg,Nat.le_of_add_le_add_right le⟩

#print axioms push
#print axioms lift
end Triangle
end Network.Net
