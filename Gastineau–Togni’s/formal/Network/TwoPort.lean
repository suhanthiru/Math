import Network.Ports
import Network.Critical

/-! Reduction at a two-edge cut. The dummy leaf at the new vertex
turns the degree condition in the smaller graph into precisely the
two different ordinary colors needed on the boundary. -/
namespace Network.Net
open Packing.Local
variable {V E : Type} {G : Net V E} {R : V → Prop} {n : Nat} {g : Graph}
  {D : G.Chart R n g} {i j k : Nat} {f h : Paint E} {x y z : V} {e d l m : E}
  {M : Catalog E} {N : Catalog V}

/-- Two paid defects, with the same ordinary color on all edges out. -/
structure Paid (G : Net V E) (M : Catalog E) (R : V → Prop) (f : Paint E) : Prop where
  funds : G.Minimum M f ∧ G.Common R f ∧ ∃ l m,
    l ≠ m ∧ G.Interior R l ∧ G.Interior R m ∧ f l = none ∧ f m = none ∧ (∃ x, G.I x l)

def Patchable (G : Net V E) (R : V → Prop) :=
  ∀ f, G.Common R f → ∃ h, G.Patch R f h 2

theorem Patch.mono {a b : Nat} (p : G.Patch R f h a) (le : a ≤ b) :
    G.Patch R f h b := by
  obtain ⟨l,small,rest⟩ := p.cost
  exact ⟨p.agree,p.proper,⟨l,Nat.le_trans small le,rest⟩,p.safe,p.far⟩

theorem Minimum.same_cost {u : Paint E} (mf : G.Minimum M f) (pu : G.Proper u)
    (cost : M.cost u ≤ M.cost f) : G.Minimum M u :=
  ⟨pu,fun v pv => Nat.le_trans cost (mf.2 v pv)⟩

namespace Chart
theorem Painted.inside_far {c : List Nat} {P : Palette} {ports : List Nat} {diff : Bool}
    (ph : D.Painted f h c P) (ok : packing g c = true)
    (fits : D.Fits f P ports diff) (buf : buffer g c ports = true)
    (te : G.Interior R e) (he : h e = none) (ix : G.I x e) (oy : ¬R y) : ¬G.Close x y := by
  have rx := te _ ix
  have step : ∀ w, ¬R w → ¬G.Adj x w := by
    rintro w ow ⟨d,j⟩
    exact (ph.buffered ok fits buf te he ix rx j.left (outer j.right ow)).1 rfl
  rintro (eq|a|⟨z,a,b⟩)
  · exact oy (eq ▸ rx)
  · exact step _ oy a
  by_cases t : R z
  · obtain ⟨d,j⟩ := b
    exact (ph.buffered ok fits buf te he ix t j.left (outer j.right oy)).2 a
  · exact step _ t a

namespace Gates
variable (B : D.Gates i j e d)
include B

theorem push {u v : V} (F : G.Tripod R (D.v i) e d l u v (D.v j))
    (M : Catalog E) (pf : G.Proper f) (same : G.Common R f) (ne : l ≠ m)
    (il : G.Interior R l) (im : G.Interior R m) (hl : f l = none) (hm : f m = none) :
    ∃ t, F.fan.graph.Proper t ∧ M.cost t + 1 ≤ M.cost f ∧ G.Pinned f t := by
  let t := put f l (some Hue.Y)
  have keep : ∀ a, ¬G.Interior R a → t a = f a :=
    fun a o => put_off (e := l) (d := a) (fun eq => o (eq.symm ▸ il)) _ _
  have out : G.OutsideProper R t := by
    intro x r a b c ia ib ha hb
    rw [keep _ (outer ia r)] at ha
    rw [keep _ (outer ib r)] at hb
    exact pf ia ib ha hb
  have left := (keep _ B.outL).trans (same (D.inside B.left) B.first B.outL)
  have lost : ∀ a ∈ [l,m], G.Interior R a ∧ f a = none := by
    intro a ha
    simp at ha
    rcases ha with rfl|rfl <;> exact ⟨by assumption,by assumption⟩
  have arms : ∀ a, F.fan.arm a → a = e ∨ a = l ∨ a = d := fun _ h => h.imp_right Or.symm
  obtain ⟨a,pa,ca,agree⟩ := F.fan.drop_arm M [l,m] (by simp [ne]) lost out
    (fun a o => by rw [keep _ o]; exact id) arms left (put_at f l (some Hue.Y)) (by decide)
  change M.cost a + 2 ≤ M.cost f + 1 at ca
  refine ⟨a,pa,by omega,?_⟩
  intro x t' ix leaf
  have off := outer ix (show ¬R x from fun r => (D.site.good r).1 leaf)
  refine (agree t' off ?_).trans (keep t' off)
  rintro rfl
  have g := D.site.good (D.inside B.right)
  exact g.2 ⟨x,⟨_,B.second,ix,fun eq => g.1 (eq.symm ▸ leaf)⟩,leaf⟩

theorem pull_details {u v : V} (F : G.Tripod R (D.v i) e d l u v (D.v j))
    (M : Catalog E) (pack : F.fan.graph.Packing f) {c : List Nat} (ok : packing g c = true)
    (one : c.count 3 = 1) (bd : boundary g c [i,j] true = true)
    (buf : buffer g c [i,j] = true) :
    ∃ t, G.Packing t ∧ M.cost t ≤ M.cost f + 1 ∧ G.Pinned f t ∧ G.Patch R f t 1 := by
  have mark : F.fan.graph.Marked (D.v i) :=
    ⟨_,⟨_,F.lastLeg⟩,F.fan.pendant (D.inside B.right) B.distinct.symm⟩
  have ordinary : ∀ a, F.fan.graph.I (D.v i) a → ∃ t, f a = some t := by
    intro a ia
    cases ha : f a with
    | none => exact False.elim ((pack.2 _ ha _ ia).2.1 mark)
    | some t => exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := ordinary _ F.star.l
  obtain ⟨b,hb⟩ := ordinary _ F.star.m
  have diff := pack.1.diff F.star.l F.star.m B.edges ha hb
  let P : Palette := ⟨a,b,_,Hue.complete diff⟩
  have fits : D.Fits f P [i,j] true := B.fits ha hb
  obtain ⟨t,pt⟩ := D.paint f P ok
  have pat := pt.patch ok fits bd
  refine ⟨t,F.fan.lift pack pat ?_,by rw [← one]; exact pat.increase M,?_,by rw [←one]; exact pat⟩
  rotate_left
  · exact fun _ _ i leaf => pat.agree (outer i (fun r => (D.site.good r).1 leaf))
  intro r s tr hr ts hs x ix y iy
  apply pt.inside_far ok fits buf tr hr ix
  intro ry
  rcases B.only ry iy ts with rfl | rfl <;> grind

theorem pull {u v : V} (F : G.Tripod R (D.v i) e d l u v (D.v j))
    (M : Catalog E) (pack : F.fan.graph.Packing f) {c : List Nat} (ok : packing g c = true)
    (one : c.count 3 = 1) (bd : boundary g c [i,j] true = true)
    (buf : buffer g c [i,j] = true) :
    ∃ t, G.Packing t ∧ M.cost t ≤ M.cost f + 1 ∧ G.Pinned f t := by
  obtain ⟨t,p,cost,q,_⟩ := B.pull_details F M pack ok one bd buf
  exact ⟨t,p,cost,q⟩

theorem impossible (B0 : G.Critical N M f) (paid : G.Paid M R f) (size : 3 ≤ n)
    {c : List Nat} (ok : packing g c = true) (one : c.count 3 = 1)
    (bd : boundary g c [i,j] true = true) (buf : buffer g c [i,j] = true) : False := by
  obtain ⟨mf,same,l,m,ne,il,im,hl,hm,has⟩ := paid.funds
  obtain ⟨u,v,ou,ov,F⟩ := B.tripod il has
  obtain ⟨k,hk,ki,kj⟩ : ∃ k, k < n ∧ k ≠ i ∧ k ≠ j := by
    by_cases h : 0 = i ∨ 0 = j
    · by_cases w : 1 = i ∨ 1 = j
      · exact ⟨2,by omega,by omega,by omega⟩
      · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨0,by omega,by omega,by omega⟩
  have small := F.smaller N (D.inside hk) (fun h => ki (D.inj hk B.left h))
    (fun h => ou (h ▸ D.inside hk)) (fun h => ov (h ▸ D.inside hk))
    (fun h => kj (D.inj hk B.right h))
  have conn := F.fan.connected B0.conn
  have no : ¬ F.fan.graph.Exceptional := fun ex =>
    ex.no_leaf conn ⟨_,F.lastLeg.right⟩ (F.fan.pendant (D.inside B.right) B.distinct.symm)
  obtain ⟨w,pw,cw,keep⟩ := B.push F M mf.1 same ne il im hl hm
  obtain ⟨z,pz,cz,pin⟩ := (B0.small _ conn no small).use pw
  obtain ⟨t,pt,ct,agree⟩ := B.pull F M pz ok one bd buf
  have lower := mf.2 t pt.1
  have k := pin (by omega)
  refine B0.fail ⟨t,pt,by omega,keep.trans (Pinned.trans ?_ agree)⟩
  intro x a ia leaf
  have out : ¬R x := fun r => (D.site.good r).1 leaf
  exact k ((F.fan.outside out).mpr ia) (F.fan.leaf out leaf)

#print axioms impossible
end Gates
end Chart
end Network.Net
