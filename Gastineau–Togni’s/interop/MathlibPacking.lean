import Network
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Packing edge-colorings in Mathlib

This optional interface uses SimpleGraph, its actual edge subtype,
lineGraph, dist, degree and graph isomorphism. The colors are Fin 4.
The exceptional graphs use an outer pentagon and inner pentagram,
independently of the two-pentagon labeling of the main proof.
-/
noncomputable section
namespace CubicPacking
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Colors 0, 1, 2 are matchings. Color 3 is for uncolored edges. -/
def Partial (f : G.edgeSet → Fin 4) : Prop :=
  ∀ ⦃e d⦄, G.lineGraph.Adj e d → f e = f d → f e = 3

def Packing (f : G.edgeSet → Fin 4) : Prop :=
  Partial G f ∧ ∀ ⦃e d⦄, e ≠ d → f e = 3 → f d = 3 → 4 ≤ G.lineGraph.dist e d

def Count (f : G.edgeSet → Fin 4) :=
  (Finset.univ.filter fun e => f e = 3).card

def Full (f : G.edgeSet → Fin 4) : Prop :=
  ∀ ⦃e x⦄, f e = 3 → x ∈ (e : Sym2 V) → G.degree x = 3

/-- The incidence test for a partial coloring after deleting S. -/
def PartialAway (S : Set G.edgeSet) (f : G.edgeSet → Fin 4) : Prop :=
  ∀ ⦃e d⦄, G.lineGraph.Adj e d → e ∉ S → d ∉ S → f e = f d → f e = 3

/-- The minimum number of blanks after removing S. Entries in S
can always be given 0, so they do not contribute at a minimum. -/
def afterDeleting (S : Set G.edgeSet) : ℕ := by
  classical
  exact Nat.find (show ∃ n, ∃ f, PartialAway G S f ∧ Count G f = n from
    ⟨_,fun _ => 3,fun _ _ _ _ _ _ => rfl,rfl⟩)

def resistance : ℕ := afterDeleting G ∅

/-- Missing ordinary colors specified at vertices, using colors 0, 1, 2. -/
def Avoids (R : V → Finset (Fin 3)) (f : G.edgeSet → Fin 4) : Prop :=
  ∀ ⦃x : V⦄ ⦃e : G.edgeSet⦄ ⦃a : Fin 3⦄, x ∈ (e : Sym2 V) → a ∈ R x → f e ≠ Fin.castSucc a

def listed (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  fromRel (fun i j => (i.val,j.val) ∈ es)

def Petersen : SimpleGraph (Fin 10) := listed 10 [
    (0,1),(1,2),(2,3),(3,4),(4,0),
    (5,7),(7,9),(9,6),(6,8),(8,5),
    (0,5),(1,6),(2,7),(3,8),(4,9)]

def Tietze : SimpleGraph (Fin 12) := listed 12 [
    (0,1),(1,2),(2,3),(3,4),(4,10),
    (5,7),(7,9),(9,6),(6,8),(8,5),
    (11,5),(1,6),(2,7),(3,8),(4,9),
    (0,10),(10,11),(11,0)]

namespace Proof
open Network

def allOf (α : Type) [Fintype α] : Catalog α where
  all := Finset.univ.toList
  nodup := Finset.nodup_toList _
  mem := by simp

def star (x : V) : Finset G.edgeSet :=
  Finset.univ.filter fun e : G.edgeSet => x ∈ (e : Sym2 V)

theorem size (x : V) : (star G x).card = G.degree x := by
  let ι : G.edgeSet ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
  have eq : (star G x).map ι = G.incidenceFinset x := by
    ext e
    rw [Finset.mem_map, G.mem_incidenceFinset]
    constructor
    · rintro ⟨a,h,rfl⟩
      exact ⟨a.property,(Finset.mem_filter.mp h).2⟩
    · rintro ⟨h,m⟩
      exact ⟨⟨e,h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩, rfl⟩
  rw [← Finset.card_map ι, eq, G.card_incidenceFinset_eq_degree]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem ends (e : G.edgeSet) :
    ∃ x y, x ≠ y ∧ x ∈ (e : Sym2 V) ∧ y ∈ (e : Sym2 V) ∧
      ∀ z, z ∈ (e : Sym2 V) → z = x ∨ z = y := by
  obtain ⟨e, h⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact ⟨x,y,(G.mem_edgeSet.mp h).ne,Sym2.mem_mk_left _ _,
      Sym2.mem_mk_right _ _, fun _ => Sym2.mem_iff.mp⟩

variable (bound : ∀ x, G.degree x ≤ 3)

include bound in
def model : Subcubic V G.edgeSet where
  row x := (star G x).toList
  distinct _ := Finset.nodup_toList _
  degree x := by simp [size, bound x]
  ends e := by simpa [star] using ends G e
  simple := by
    simp only [star, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun _ _ _ _ ne i j k l => Subtype.ext (Sym2.eq_of_ne_mem ne i j k l)

theorem incident {x : V} {e : G.edgeSet} :
    e ∈ (model G bound).row x ↔ x ∈ (e : Sym2 V) := by simp [model, star]

theorem degree (x : V) : ((model G bound).row x).length = G.degree x := by
  simp [model,size]

theorem adjacent {x y : V} : (model G bound).Adj x y ↔ G.Adj x y := by
  simp only [Subcubic.Adj, incident]
  constructor
  · rintro ⟨e,h,k,ne⟩
    have eq : (e : Sym2 V) = s(x,y) :=
      Sym2.eq_of_ne_mem ne h k (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    exact G.mem_edgeSet.mp (eq ▸ e.property)
  · intro h
    exact ⟨⟨s(x,y),G.mem_edgeSet.mpr h⟩,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _,h.ne⟩

theorem connected (conn : G.Connected) : (model G bound).Connected := by
  rintro P ⟨x,hx⟩ step y
  obtain ⟨w⟩ := conn.preconnected x y
  induction w with
  | nil => exact hx
  | cons h _ ih => exact ih (step ((adjacent G bound).mpr h) hx)

theorem line {e d : G.edgeSet} :
    G.lineGraph.Adj e d ↔ e ≠ d ∧ (model G bound).Meet e d := by
  simp only [lineGraph_adj_iff_exists,Subcubic.Meet,incident]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem same {e d : G.edgeSet} {x : V} (i : x ∈ (e : Sym2 V)) (j : x ∈ (d : Sym2 V)) :
    G.lineGraph.Reachable e d := by
  classical
  by_cases eq : e = d
  · exact eq ▸ Reachable.refl _
  exact (lineGraph_adj_iff_exists.mpr ⟨eq,x,i,j⟩).reachable

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem reaches (conn : G.Connected) (e d : G.edgeSet) : G.lineGraph.Reachable e d := by
  have point (a : G.edgeSet) : ∃ x : V, x ∈ (a : Sym2 V) := by
    obtain ⟨x,_,_,h,_,_⟩ := ends G a
    exact ⟨x,h⟩
  obtain ⟨x,i⟩ := point e
  obtain ⟨y,j⟩ := point d
  obtain ⟨w⟩ := conn.preconnected x y
  induction w generalizing e with
  | nil => exact same G i j
  | @cons x z y p _ ih =>
    let t : G.edgeSet := ⟨s(x,z),G.mem_edgeSet.mpr p⟩
    have hx : x ∈ (t : Sym2 V) := Sym2.mem_mk_left _ _
    have hz : z ∈ (t : Sym2 V) := Sym2.mem_mk_right _ _
    exact (same G i hx).trans (ih t hz j)

theorem short {e d : G.edgeSet} (p : G.lineGraph.Walk e d) :
    (model G bound).Walk p.length d e := by
  induction p with
  | nil => exact .zero _
  | cons h _ ih =>
    rw [Walk.length_cons]
    exact .step ih ((line G bound).mp h.symm).1 ((line G bound).mp h.symm).2

theorem length {e d : G.edgeSet} {n : ℕ} (p : (model G bound).Walk n e d) :
    ∃ w : G.lineGraph.Walk d e, w.length = n := by
  induction p with
  | zero => exact ⟨.nil,rfl⟩
  | step _ h t ih =>
    obtain ⟨w,rfl⟩ := ih
    exact ⟨.cons ((line G bound).mpr ⟨h,t⟩).symm w, Walk.length_cons _ _⟩

/-- Swap the cyclic and star labelings of the inner pentagon. -/
def relabel (n : ℕ) (hn : 10 ≤ n) (k : ℕ) (i : Fin n) : Fin n :=
  if 5 ≤ i.val ∧ i.val < 10 then ⟨5 + (k*(i.val-5))%5, by omega⟩ else i

def pMap : Fin 10 ≃ Fin 10 where
  toFun := relabel 10 (by decide) 3
  invFun := relabel 10 (by decide) 2
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def tMap : Fin 12 ≃ Fin 12 where
  toFun := relabel 12 (by decide) 3
  invFun := relabel 12 (by decide) 2
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

theorem pView : ∀ i j : Fin 10, Petersen.Adj (pMap i) (pMap j) ↔
    _root_.Packing.Local.edge i j ∈ _root_.Packing.Local.P := by
  simp only [Petersen,listed,fromRel_adj]
  decide +kernel

theorem tView : ∀ i j : Fin 12, Tietze.Adj (tMap i) (tMap j) ↔
    _root_.Packing.Local.edge i j ∈ _root_.Packing.Local.T := by
  simp only [Tietze,listed,fromRel_adj]
  decide +kernel

theorem isomorphic (conn : G.Connected) {n : ℕ} {H : SimpleGraph (Fin n)}
    (φ : Fin n ≃ Fin n) {es : _root_.Packing.Local.Graph}
    (view : ∀ i j, H.Adj (φ i) (φ j) ↔ _root_.Packing.Local.edge i j ∈ es) :
    (model G bound).Isomorphic n es ↔ Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨v,inj,surj,adj⟩
    let f : Fin n → V := fun i => v i.val
    have bij : Function.Bijective f := by
      constructor
      · exact fun i j h => Fin.ext (inj i.isLt j.isLt h)
      · intro x
        obtain ⟨i,h,r⟩ := surj x
        exact ⟨⟨i,h⟩,r⟩
    let z := Equiv.ofBijective f bij
    suffices Nonempty (H ≃g G) from this.map (·.symm)
    refine ⟨⟨φ.symm.trans z, ?_⟩⟩
    intro i j
    obtain ⟨a,rfl⟩ := φ.surjective i
    obtain ⟨b,rfl⟩ := φ.surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,view]
    exact (adjacent G bound).symm.trans (adj a.isLt b.isLt)
  · rintro ⟨h⟩
    let d := Classical.choice conn.nonempty
    let v : ℕ → V := fun i => if hi : i < n then h.symm (φ ⟨i,hi⟩) else d
    refine ⟨v,?_,?_,?_⟩
    · intro i j hi hj eq
      simp only [v, dif_pos hi, dif_pos hj] at eq
      exact congrArg Fin.val (φ.injective (h.symm.injective eq))
    · intro x
      obtain ⟨i, hi⟩ := φ.surjective (h x)
      refine ⟨i.val,i.isLt,?_⟩
      simp [v, hi]
    · intro i j hi hj
      rw [adjacent]
      simp only [v, dif_pos hi, dif_pos hj]
      exact h.symm.map_adj_iff.trans (view ⟨i,hi⟩ ⟨j,hj⟩)

theorem named (conn : G.Connected) :
    ¬(model G bound).Exceptional ↔
    ¬Nonempty (G ≃g Petersen) ∧ ¬Nonempty (G ≃g Tietze) := by
  rw [Subcubic.Exceptional, Subcubic.Petersen, Subcubic.Tietze,
      isomorphic G bound conn pMap pView, isomorphic G bound conn tMap tView, not_or]

def digit : Option Hue ≃ Fin 4 where
  toFun
    | some .X => 0
    | some .Y => 1
    | some .Z => 2
    | none => 3
  invFun := fun i => if i = 0 then some .X else if i = 1 then some .Y else
    if i = 2 then some .Z else none
  left_inv := by
    rintro (_ | (_|_|_)) <;> rfl
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

@[simp] theorem blank (a : Option Hue) : digit a = 3 ↔ a = none :=
  digit.injective.eq_iff (b := none)

theorem proper (f : Paint G.edgeSet) :
    Partial G (digit ∘ f) ↔ (model G bound).Proper f := by
  constructor
  · intro h x e d c i j p q
    apply Classical.byContradiction
    intro ne
    have m := h ((line G bound).mpr ⟨ne,x,i,j⟩) (congrArg digit (p.trans q.symm))
    have := (blank (f e)).mp m
    simp [p] at this
  · intro h e d adj eq
    obtain ⟨ne,x,i,j⟩ := (line G bound).mp adj
    apply (blank (f e)).mpr
    have ef : f e = f d := digit.injective eq
    cases he : f e with
    | none => rfl
    | some c => exact False.elim (ne (h i j he (ef.symm.trans he)))

theorem packing (conn : G.Connected) (f : Paint G.edgeSet) :
    Packing G (digit ∘ f) ↔ (model G bound).LinePacking f := by
  rw [Packing, Subcubic.LinePacking, proper G bound f]
  simp only [Function.comp_apply, blank]
  apply and_congr_right
  intro _
  constructor
  · intro h e d fe fd ne k w
    obtain ⟨q,rfl⟩ := length G bound w
    exact (h ne.symm fd fe).trans (dist_le q)
  · intro h e d ne fe fd
    obtain ⟨p,eq⟩ := (reaches G conn e d).exists_walk_length_eq_dist
    rw [← eq]
    exact h fd fe ne.symm p.length (short G bound p)

theorem full (f : Paint G.edgeSet) :
    Full G (digit ∘ f) ↔ (model G bound).FullEnds f := by
  simp only [Full, Subcubic.FullEnds, Function.comp_apply, blank, incident, degree]

theorem count (f : Paint G.edgeSet) :
    Count G (digit ∘ f) = (allOf G.edgeSet).cost f := by
  rw [Count, Catalog.cost, Catalog.blanks, ← List.toFinset_card_of_nodup
    ((allOf G.edgeSet).nodup.filter _)]
  simp [allOf, List.toFinset_filter]

theorem exists_after (S : Set G.edgeSet) :
    ∃ f, PartialAway G S f ∧ Count G f = afterDeleting G S := by
  classical
  unfold afterDeleting
  exact Nat.find_spec (show ∃ n, ∃ f, PartialAway G S f ∧ Count G f = n from
    ⟨_,fun _ => 3,fun _ _ _ _ _ _ => rfl,rfl⟩)

theorem le_after (S : Set G.edgeSet) (f : G.edgeSet → Fin 4) (p : PartialAway G S f) :
    afterDeleting G S ≤ Count G f := by
  classical
  unfold afterDeleting
  exact Nat.find_min' _ ⟨f,p,rfl⟩

theorem minimum {f : Paint G.edgeSet}
    (opt : (model G bound).Optimal (allOf G.edgeSet) f)
    (p : Partial G (digit ∘ f)) : Count G (digit ∘ f) = resistance G := by
  apply Nat.le_antisymm
  · obtain ⟨g,pg,cg⟩ := exists_after G ∅
    let t := digit.symm ∘ g
    have eq : digit ∘ t = g := funext fun e => digit.apply_symm_apply (g e)
    have pp : Partial G g := fun _ _ a => pg a (by simp) (by simp)
    have pt : Partial G (digit ∘ t) := eq.symm ▸ pp
    have h := opt t ((proper G bound t).mp pt)
    rw [← count G f,← count G t,eq,cg] at h
    exact h
  · exact le_after _ ∅ _ (fun _ _ a _ _ => p a)

theorem off {f : Paint G.edgeSet} {S : Set G.edgeSet}
    (h : Count G (digit ∘ f) = afterDeleting G S) :
    (model G bound).OffOptimal (· ∈ S) (allOf G.edgeSet) f := by
  intro g pg
  have pp : PartialAway G S (digit ∘ g) := by
    intro e d a eS dS eq
    obtain ⟨ne,x,i,j⟩ := (line G bound).mp a
    apply (blank (g e)).mpr
    have ef : g e = g d := digit.injective eq
    cases he : g e with
    | none => rfl
    | some c => exact False.elim (ne (pg i j eS dS he (ef.symm.trans he)))
  rw [← count G f,← count G g,h]
  exact le_after G S _ pp

def hue : Fin 3 → Hue := fun a => (digit.symm (Fin.castSucc a)).getD .X

@[simp] theorem colored (a : Fin 3) : digit (some (hue a)) = Fin.castSucc a := by
  revert a
  decide +kernel

theorem faithful : Function.Injective hue := by
  intro a b h
  have eq := congrArg (fun c => digit (some c)) h
  simpa using eq

def reserve (R : V → Finset (Fin 3)) (x : V) : List Hue :=
  (R x).toList.map hue

theorem avoids (R : V → Finset (Fin 3)) (f : Paint G.edgeSet) :
    (model G bound).Avoids (reserve R) f ↔ Avoids G R (digit ∘ f) := by
  constructor
  · intro av x e a i h eq
    have mem : hue a ∈ reserve R x := List.mem_map.mpr ⟨a,Finset.mem_toList.mpr h,rfl⟩
    exact av ((incident G bound).mpr i) mem (digit.injective (eq.trans (colored a).symm))
  · intro av x e c i h eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact av ((incident G bound).mp i) (Finset.mem_toList.mp ha)
      ((congrArg digit eq).trans (colored a))

theorem reserves (R : V → Finset (Fin 3)) (card : ∀ x, (R x).card = 3 - G.degree x) :
    (model G bound).Reserves (reserve R) := by
  refine ⟨fun x => ?_,fun x => (Finset.nodup_toList _).map faithful⟩
  simp only [reserve, List.length_map, Finset.length_toList,degree,card]

theorem cut {e : G.edgeSet} (h : G.IsBridge (e : Sym2 V)) : (model G bound).Bridge e := by
  obtain ⟨x,y,ne,i,j,_⟩ := ends G e
  have es : (e : Sym2 V) = s(x,y) :=
    Sym2.eq_of_ne_mem ne i j (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
  rw [es,isBridge_iff] at h
  let K := G \ fromEdgeSet {s(x,y)}
  refine ⟨K.Reachable x,⟨x,y,(incident G bound).mpr i,(incident G bound).mpr j,
    Reachable.rfl,h.2⟩,?_⟩
  intro u v d hu hv m n
  apply Classical.byContradiction
  intro diff
  have uv : u ≠ v := fun eq => n (eq ▸ m)
  have ds : (d : Sym2 V) = s(u,v) :=
    Sym2.eq_of_ne_mem uv ((incident G bound).mp hu) ((incident G bound).mp hv)
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
  have hit : (d : Sym2 V) ∈ K.edgeSet := by
    simp only [K,edgeSet_sdiff,edgeSet_fromEdgeSet,edgeSet_sdiff_sdiff_isDiag]
    exact ⟨d.property,fun hd => diff (Subtype.ext ((Set.mem_singleton_iff.mp hd).trans es.symm))⟩
  rw [ds] at hit
  exact n (m.trans (K.mem_edgeSet.mp hit).reachable)

theorem properAway (S : Set G.edgeSet) (f : Paint G.edgeSet)
    (p : PartialAway G S (digit ∘ f)) :
    (model G bound).ProperAway (· ∈ S) f := by
  intro x e d c i j he hd u v
  apply Classical.byContradiction
  intro ne
  have m := p ((line G bound).mpr ⟨ne,x,i,j⟩) he hd (congrArg digit (u.trans v.symm))
  have := (blank (f e)).mp m
  simp [u] at this

end Proof
open Proof

/-- An optimal fourth color for the actual Mathlib line graph. -/
theorem minimum_packing (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3)
    (notP : ¬Nonempty (G ≃g Petersen)) (notT : ¬Nonempty (G ≃g Tietze)) :
    ∃ f : G.edgeSet → Fin 4, Packing G f ∧ Full G f ∧
      ∀ g, Partial G g → Count G f ≤ Count G g := by
  obtain ⟨f,h,u,v⟩ := Network.Subcubic.minimum_packing (allOf V) (allOf G.edgeSet)
    (connected G bound conn) ((named G bound conn).mpr ⟨notP,notT⟩)
  refine ⟨_,(packing G bound conn f).mpr h,(full G bound f).mpr u,?_⟩
  intro g pg
  let t := digit.symm ∘ g
  have eq : digit ∘ t = g := funext fun e => digit.apply_symm_apply (g e)
  have pt : Partial G (digit ∘ t) := eq.symm ▸ pg
  have le := v t ((proper G bound t).mp pt)
  rw [← count G f, ← count G t, eq] at le
  exact le

/-- The two exceptional isomorphism types are precisely the obstructions. -/
theorem characterization (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3) :
    (∃ f : G.edgeSet → Fin 4, Packing G f) ↔
    ¬Nonempty (G ≃g Petersen) ∧ ¬Nonempty (G ≃g Tietze) := by
  constructor
  · rintro ⟨g,h⟩
    apply (named G bound conn).mp
    apply (Network.Subcubic.characterization (allOf V) (allOf G.edgeSet)
      (connected G bound conn)).mp
    let t := digit.symm ∘ g
    have eq : digit ∘ t = g := funext fun e => digit.apply_symm_apply (g e)
    exact ⟨t,(packing G bound conn t).mp (eq.symm ▸ h)⟩
  · rintro ⟨p,t⟩
    obtain ⟨f,h,_⟩ := minimum_packing G conn bound p t
    exact ⟨f,h⟩

/-- Gastineau and Togni's conjecture with each coloring condition displayed. -/
theorem gastineau_togni (conn : G.Connected) (cub : G.IsRegularOfDegree 3)
    (notP : ¬Nonempty (G ≃g Petersen)) (notT : ¬Nonempty (G ≃g Tietze)) :
    ∃ f : G.edgeSet → Fin 4,
      (∀ ⦃e d⦄, G.lineGraph.Adj e d → f e = f d → f e = 3) ∧
      ∀ ⦃e d⦄, e ≠ d → f e = 3 → f d = 3 → 4 ≤ G.lineGraph.dist e d :=
  (characterization G conn (fun x => (cub.degree_eq x).le)).mpr ⟨notP,notT⟩

/-- The negative answer at k = 3 in Question 3.8. -/
theorem above_twelve (conn : G.Connected) (cub : G.IsRegularOfDegree 3)
    (large : 12 < Fintype.card V) : ∃ f : G.edgeSet → Fin 4, Packing G f := by
  apply gastineau_togni G conn cub
  · rintro ⟨e⟩
    have h : Fintype.card V = 10 := (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin 10)
    omega
  · rintro ⟨e⟩
    have h : Fintype.card V = 12 := (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin 12)
    omega

/-- Any feasible prescription of absent colors persists at optimal size. -/
theorem prescribed_packing (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3)
    (notP : ¬Nonempty (G ≃g Petersen)) (notT : ¬Nonempty (G ≃g Tietze))
    (R : V → Finset (Fin 3)) (card : ∀ x, (R x).card = 3 - G.degree x)
    (f : G.edgeSet → Fin 4) (p : Partial G f) (best : Count G f = resistance G)
    (av : Avoids G R f) :
    ∃ g, Packing G g ∧ Full G g ∧ Count G g = resistance G ∧ Avoids G R g := by
  let t := digit.symm ∘ f
  have eq : digit ∘ t = f := funext fun e => digit.apply_symm_apply (f e)
  have pt := (proper G bound t).mp (eq.symm ▸ p)
  have opt : (model G bound).Optimal (allOf G.edgeSet) t :=
    fun g q => off G bound (S := ∅) (show Count G (digit ∘ t) = resistance G by rw [eq,best])
      g (fun _ _ _ _ i j _ _ => q i j)
  obtain ⟨g,pg,hg,cg,ag⟩ := Network.Subcubic.prescribed_packing (allOf V) (allOf G.edgeSet)
    (connected G bound conn) ((named G bound conn).mpr ⟨notP,notT⟩)
    (reserves G bound R card) pt opt ((avoids G bound R t).mpr (eq.symm ▸ av))
  have pack := (packing G bound conn g).mpr pg
  exact ⟨_,pack,(full G bound g).mpr hg,minimum G bound cg pack.1,(avoids G bound R g).mp ag⟩

/-- If deleting S does not lower resistance, retain all its colors from any
minimum coloring and give every edge meeting S an ordinary color. -/
theorem fixed_edges (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3)
    (notP : ¬Nonempty (G ≃g Petersen)) (notT : ¬Nonempty (G ≃g Tietze))
    (S : Set G.edgeSet) (same : afterDeleting G S = resistance G)
    (f : G.edgeSet → Fin 4) (p : Partial G f) (best : Count G f = resistance G) :
    ∃ g, Packing G g ∧ Full G g ∧ Count G g = resistance G ∧
      (∀ e ∈ S, g e = f e) ∧
      ∀ e ∈ S, ∀ d : G.edgeSet, ∀ x : V, x ∈ (e : Sym2 V) → x ∈ (d : Sym2 V) → g d ≠ 3 := by
  let t := digit.symm ∘ f
  have eq : digit ∘ t = f := funext fun e => digit.apply_symm_apply (f e)
  have pt := (proper G bound t).mp (eq.symm ▸ p)
  have opt := off G bound (S := S) (f := t) (by rw [eq,best,same])
  obtain ⟨g,pg,hg,cg,keep,free⟩ := Network.Subcubic.fixed_edges (allOf V) (allOf G.edgeSet)
    (connected G bound conn) ((named G bound conn).mpr ⟨notP,notT⟩) pt opt
  have pack := (packing G bound conn g).mpr pg
  refine ⟨_,pack,(full G bound g).mpr hg,minimum G bound cg pack.1,?_,?_⟩
  · exact fun e h => (congrArg digit (keep e h)).trans (congrFun eq e)
  · intro e he d x i j b
    exact free ((incident G bound).mpr i) ((incident G bound).mpr j) he ((blank _).mp b)

#print axioms prescribed_packing
#print axioms fixed_edges

/-- Deleting any set of bridges does not lower resistance. -/
theorem bridge_resistance (bound : ∀ x, G.degree x ≤ 3)
    (S : Set G.edgeSet) (bridges : ∀ e ∈ S, G.IsBridge (e : Sym2 V)) :
    afterDeleting G S = resistance G := by
  apply Nat.le_antisymm
  · obtain ⟨f,p,c⟩ := exists_after G ∅
    exact (le_after G S f (fun _ _ a _ _ => p a (by simp) (by simp))).trans c.le
  · obtain ⟨f,p,c⟩ := exists_after G S
    let t := digit.symm ∘ f
    have eq : digit ∘ t = f := funext fun e => digit.apply_symm_apply (f e)
    have pt := properAway G bound S t (eq.symm ▸ p)
    obtain ⟨g,pg,cc,_⟩ := Network.Subcubic.Bridge.restore (allOf G.edgeSet)
      (fun e h => cut G bound (bridges e h)) t pt
    have ord := (proper G bound g).mpr pg
    rw [← count G g,← count G t,eq,c] at cc
    exact (le_after G ∅ (digit ∘ g) (fun _ _ a _ _ => ord a)).trans cc

/-- In the presence of a bridge, the exceptions need no separate test. -/
theorem bridge_packing (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3)
    (has : ∃ e, G.IsBridge e) (f : G.edgeSet → Fin 4)
    (p : Partial G f) (best : Count G f = resistance G) :
    ∃ g, Packing G g ∧ Full G g ∧ Count G g = resistance G ∧
      (∀ e : G.edgeSet, G.IsBridge (e : Sym2 V) → g e = f e) ∧
      ∀ e d : G.edgeSet, G.IsBridge (e : Sym2 V) →
        ∀ x : V, x ∈ (e : Sym2 V) → x ∈ (d : Sym2 V) → g d ≠ 3 := by
  let t := digit.symm ∘ f
  have eq : digit ∘ t = f := funext fun e => digit.apply_symm_apply (f e)
  have pt := (proper G bound t).mp (eq.symm ▸ p)
  have opt : (model G bound).Optimal (allOf G.edgeSet) t :=
    fun g q => off G bound (S := ∅) (show Count G (digit ∘ t) = resistance G by rw [eq,best])
      g (fun _ _ _ _ i j _ _ => q i j)
  obtain ⟨e,be⟩ := has
  have any : ∃ d, (model G bound).Bridge d := ⟨⟨e,be.1⟩,cut G bound be⟩
  obtain ⟨g,pg,hg,cg,keep,free⟩ := Network.Subcubic.bridge_packing (allOf V) (allOf G.edgeSet)
    (connected G bound conn) any pt opt
  have pack := (packing G bound conn g).mpr pg
  refine ⟨_,pack,(full G bound g).mpr hg,minimum G bound cg pack.1,?_,?_⟩
  · exact fun e h => (congrArg digit (keep e (cut G bound h))).trans (congrFun eq e)
  · intro e d he x i j b
    exact free ((incident G bound).mpr i) ((incident G bound).mpr j)
      (cut G bound he) ((blank _).mp b)

#print axioms bridge_resistance
#print axioms bridge_packing

/-- Closed-neighborhood avoidance, in the original path metric. -/
def ClearAt (x : V) (f : G.edgeSet → Fin 4) : Prop :=
  ∀ ⦃e y⦄, f e = 3 → y ∈ (e : Sym2 V) → 2 ≤ G.dist y x

theorem clearAt_of (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3)
    {f : Network.Paint G.edgeSet} {x : V} (a : (model G bound).Avoid x f) :
    ClearAt G x (digit ∘ f) := by
  intro e y he i
  obtain ⟨ne,off⟩ := a ((blank _).mp he) ((incident G bound).mpr i)
  have h0 : G.dist y x ≠ 0 := fun eq => ne (conn.dist_eq_zero_iff.mp eq)
  have h1 : G.dist y x ≠ 1 :=
    fun eq => off ((adjacent G bound).mpr (dist_eq_one_iff_adj.mp eq))
  omega

theorem root_packing (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3)
    (x : V) (small : G.degree x ≤ 2) :
    ∃ f, Packing G f ∧ Full G f ∧ Count G f = resistance G ∧ ClearAt G x f := by
  obtain ⟨f,p,h,m,a⟩ := Network.Subcubic.root_packing (allOf V) (allOf G.edgeSet)
    (connected G bound conn) x (by rw [Proof.degree G bound]; exact small)
  have pack := (packing G bound conn f).mpr p
  exact ⟨_,pack,(full G bound f).mpr h,minimum G bound m pack.1,clearAt_of G conn bound a⟩

private theorem assigned (bound : ∀ x, G.degree x ≤ 3) (S : Set G.edgeSet)
    (U : Set V) (small : ∀ x ∈ U, G.degree x ≤ 2 ∨ ∃ e ∈ S, x ∈ (e : Sym2 V))
    (apart : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ¬ (G \ fromEdgeSet (Subtype.val '' S)).Reachable x y) :
    (model G bound).Assigned (· ∈ S) (· ∈ U) := by
  let K := G \ fromEdgeSet (Subtype.val '' S)
  intro x hx
  constructor
  · rw [Proof.degree G bound]
    exact (small x hx).imp_right (fun ⟨e,h,i⟩ => ⟨e,(incident G bound).mpr i,h⟩)
  intro y hy ne
  refine ⟨K.Reachable x,?_,Reachable.rfl,apart _ hx _ hy ne⟩
  intro u v d hu hv nd m
  by_cases eq : u = v
  · exact eq ▸ m
  have ds : (d : Sym2 V) = s(u,v) :=
    Sym2.eq_of_ne_mem eq ((incident G bound).mp hu) ((incident G bound).mp hv)
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
  have hit : (d : Sym2 V) ∈ K.edgeSet := by
    simp only [K,edgeSet_sdiff,edgeSet_fromEdgeSet,edgeSet_sdiff_sdiff_isDiag]
    exact ⟨d.property,fun ⟨a,ha,h⟩ => nd ((Subtype.ext h : a = d) ▸ ha)⟩
  rw [ds] at hit
  exact m.trans (K.mem_edgeSet.mp hit).reachable

/-- One specified vertex per component after cutting S. The vertex must
have degree at most two there. All distances are in the original graph. -/
theorem assigned_packing (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3)
    (S : Set G.edgeSet) (cutSet : ∀ e ∈ S, G.IsBridge (e : Sym2 V)) (any : S.Nonempty)
    (U : Set V) (small : ∀ x ∈ U, G.degree x ≤ 2 ∨ ∃ e ∈ S, x ∈ (e : Sym2 V))
    (apart : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ¬ (G \ fromEdgeSet (Subtype.val '' S)).Reachable x y) :
    ∃ f, Packing G f ∧ Full G f ∧ Count G f = resistance G ∧
      (∀ x ∈ U, ClearAt G x f) ∧ ∀ e ∈ S, ∀ d : G.edgeSet,
        ∀ x : V, x ∈ (e : Sym2 V) → x ∈ (d : Sym2 V) → f d ≠ 3 := by
  have sel := assigned G bound S U small apart
  obtain ⟨f,p,h,m,q,a⟩ := Network.Subcubic.assigned_packing (allOf V) (allOf G.edgeSet)
    (connected G bound conn) (fun _ h => cut G bound (cutSet _ h)) any sel
  have pack := (packing G bound conn f).mpr p
  refine ⟨_,pack,(full G bound f).mpr h,minimum G bound m pack.1,
    fun _ hx => clearAt_of G conn bound (a _ hx),?_⟩
  exact fun _ he _ _ i j b =>
    q ((incident G bound).mpr i) ((incident G bound).mpr j) he ((blank _).mp b)

/-- A designated bridge gets the extra step at both ends, and every
bridge gets it at one end in that very same optimum packing. -/
theorem specified_bridge (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3)
    (d : G.edgeSet) (hd : G.IsBridge (d : Sym2 V)) :
    ∃ f, Packing G f ∧ Full G f ∧ Count G f = resistance G ∧
      (∀ x ∈ (d : Sym2 V), ClearAt G x f) ∧
      (∀ e : G.edgeSet, G.IsBridge (e : Sym2 V) → ∃ x ∈ (e : Sym2 V), ClearAt G x f) ∧
      ∀ e a : G.edgeSet, G.IsBridge (e : Sym2 V) →
        ∀ x : V, x ∈ (e : Sym2 V) → x ∈ (a : Sym2 V) → f a ≠ 3 := by
  obtain ⟨f,p,h,m,q,a,b⟩ := Network.Subcubic.specified_bridge (allOf V) (allOf G.edgeSet)
    (connected G bound conn) (cut G bound hd)
  have pack := (packing G bound conn f).mpr p
  refine ⟨_,pack,(full G bound f).mpr h,minimum G bound m pack.1,?_,?_,?_⟩
  · exact fun _ ix => clearAt_of G conn bound (a _ ((incident G bound).mpr ix))
  · intro e he
    obtain ⟨x,i,z⟩ := b _ (cut G bound he)
    exact ⟨x,(incident G bound).mp i,clearAt_of G conn bound z⟩
  exact fun _ _ he _ i j t =>
    q ((incident G bound).mpr i) ((incident G bound).mpr j) (cut G bound he) ((blank _).mp t)

/-- A feasible missing-color pattern and one protected neighborhood. -/
theorem root_with_colors (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3)
    (x : V) (small : G.degree x ≤ 2)
    (R : V → Finset (Fin 3)) (card : ∀ x, (R x).card = 3 - G.degree x)
    (f : G.edgeSet → Fin 4) (p : Partial G f) (best : Count G f = resistance G)
    (av : Avoids G R f) :
    ∃ g, Packing G g ∧ Full G g ∧ Count G g = resistance G ∧
      Avoids G R g ∧ ClearAt G x g := by
  let t := digit.symm ∘ f
  have eq : digit ∘ t = f := funext fun e => digit.apply_symm_apply (f e)
  have pt := (proper G bound t).mp (eq.symm ▸ p)
  have opt : (model G bound).Optimal (allOf G.edgeSet) t :=
    fun g q => off G bound (S := ∅) (show Count G (digit ∘ t) = resistance G by rw [eq,best])
      g (fun _ _ _ _ i j _ _ => q i j)
  obtain ⟨g,pg,hg,cg,ag,a⟩ := Network.Subcubic.root_with_colors (allOf V) (allOf G.edgeSet)
    (connected G bound conn) x (by rw [Proof.degree G bound]; exact small)
    (reserves G bound R card) pt opt ((avoids G bound R t).mpr (eq.symm ▸ av))
  have pack := (packing G bound conn g).mpr pg
  exact ⟨_,pack,(full G bound g).mpr hg,minimum G bound cg pack.1,
    (avoids G bound R g).mp ag,clearAt_of G conn bound a⟩

/-- Protected neighborhoods and fixed colors on a nonempty set whose
deletion preserves resistance. The set may contain nonbridges. -/
theorem fixed_with_roots (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3)
    (S : Set G.edgeSet) (same : afterDeleting G S = resistance G) (any : S.Nonempty)
    (U : Set V) (small : ∀ x ∈ U, G.degree x ≤ 2 ∨ ∃ e ∈ S, x ∈ (e : Sym2 V))
    (apart : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ¬ (G \ fromEdgeSet (Subtype.val '' S)).Reachable x y)
    (f : G.edgeSet → Fin 4) (p : Partial G f) (best : Count G f = resistance G) :
    ∃ g, Packing G g ∧ Full G g ∧ Count G g = resistance G ∧
      (∀ e ∈ S, g e = f e) ∧
      (∀ x ∈ U, ClearAt G x g) ∧
      ∀ e ∈ S, ∀ d : G.edgeSet, ∀ x : V, x ∈ (e : Sym2 V) → x ∈ (d : Sym2 V) → g d ≠ 3 := by
  let t := digit.symm ∘ f
  have eq : digit ∘ t = f := funext fun e => digit.apply_symm_apply (f e)
  have pt := (proper G bound t).mp (eq.symm ▸ p)
  have opt := off G bound (S := S) (f := t) (by rw [eq,best,same])
  have sel := assigned G bound S U small apart
  obtain ⟨g,pg,hg,cg,keep,free,a⟩ := Network.Subcubic.fixed_with_roots (allOf V) (allOf G.edgeSet)
    (connected G bound conn) any sel pt opt
  have pack := (packing G bound conn g).mpr pg
  refine ⟨_,pack,(full G bound g).mpr hg,minimum G bound cg pack.1,?_,
    fun _ hx => clearAt_of G conn bound (a _ hx),?_⟩
  · exact fun e h => (congrArg digit (keep e h)).trans (congrFun eq e)
  · intro e he d x i j b
    exact free ((incident G bound).mpr i) ((incident G bound).mpr j) he ((blank _).mp b)

/-- All bridge colors can be kept while protecting both ends of the
specified bridge and at least one end of every bridge. -/
theorem specified_with_colors (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3)
    (d : G.edgeSet) (hd : G.IsBridge (d : Sym2 V))
    (u : G.edgeSet → Fin 4) (p : Partial G u) (best : Count G u = resistance G) :
    ∃ f, Packing G f ∧ Full G f ∧ Count G f = resistance G ∧
      (∀ e : G.edgeSet, G.IsBridge (e : Sym2 V) → f e = u e) ∧
      (∀ x ∈ (d : Sym2 V), ClearAt G x f) ∧
      (∀ e : G.edgeSet, G.IsBridge (e : Sym2 V) → ∃ x ∈ (e : Sym2 V), ClearAt G x f) ∧
      ∀ e a : G.edgeSet, G.IsBridge (e : Sym2 V) →
        ∀ x : V, x ∈ (e : Sym2 V) → x ∈ (a : Sym2 V) → f a ≠ 3 := by
  let t := digit.symm ∘ u
  have eq : digit ∘ t = u := funext fun e => digit.apply_symm_apply (u e)
  have pt := (proper G bound t).mp (eq.symm ▸ p)
  have opt : (model G bound).Optimal (allOf G.edgeSet) t :=
    fun g q => off G bound (S := ∅) (show Count G (digit ∘ t) = resistance G by rw [eq,best])
      g (fun _ _ _ _ i j _ _ => q i j)
  obtain ⟨f,pf,h,m,k,q,a,b⟩ := Network.Subcubic.specified_with_colors (allOf V) (allOf G.edgeSet)
    (connected G bound conn) (cut G bound hd) pt opt
  have pack := (packing G bound conn f).mpr pf
  refine ⟨_,pack,(full G bound f).mpr h,minimum G bound m pack.1,?_,?_,?_,?_⟩
  · exact fun e h => (congrArg digit (k e (cut G bound h))).trans (congrFun eq e)
  · exact fun _ ix => clearAt_of G conn bound (a _ ((incident G bound).mpr ix))
  · intro e he
    obtain ⟨x,i,z⟩ := b _ (cut G bound he)
    exact ⟨x,(incident G bound).mp i,clearAt_of G conn bound z⟩
  exact fun _ _ he _ i j t =>
    q ((incident G bound).mpr i) ((incident G bound).mpr j) (cut G bound he) ((blank _).mp t)

#print axioms root_with_colors
#print axioms fixed_with_roots
#print axioms specified_with_colors

#print axioms root_packing
#print axioms assigned_packing
#print axioms specified_bridge

#print axioms above_twelve
#print axioms minimum_packing
#print axioms characterization
#print axioms gastineau_togni
end CubicPacking
