import Network.Embedding
import Network.Short

/-! Check the indexing of triangle expansions against the actual incidence
construction, including the symmetry used to put the split vertex at 0. -/
namespace Packing.Local

theorem andTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  by simpa only [Bool.and_eq_true] using h

def renameOK (n : Nat) (src dst : Graph) (p : Nat → Nat) :=
  (List.range n).all fun i => decide (p i < n) &&
    (List.range n).all fun j =>
      (p i != p j || i == j) && (!(src.contains (edge i j)) || dst.contains (edge (p i) (p j)))

def moveTo (k j : Nat) : Nat :=
  if k < 5 then
    if j < 5 then (j+k)%5 else 5+(j+2*k)%5
  else if j < 5 then 5+(j+k)%5 else (3*k+10-j)%5

def corner (n x i : Nat) : Bool := i == x || decide (n ≤ i)
def seat (n : Nat) (g : Graph) (x i : Nat) : Nat :=
  (nbrs n g x)[if i = x then 0 else i+1-n]?.getD n

def fitsSplit (n : Nat) (g : Graph) (x : Nat) (h : Graph) :=
  let c := corner n x
  let p := seat n g x
  (List.range (n+2)).all fun i =>
    (if c i then decide (p i < n) && g.contains (edge x (p i))
     else decide (i < n) && i != x) &&
    (List.range (n+2)).all fun j =>
      (!(c i && c j) || p i != p j || i == j) &&
      (!h.contains (edge i j) ||
        if c i then (if c j then i != j else p i == j)
        else (if c j then p j == i else g.contains (edge i j)))

set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

theorem transitive : ((List.range 10).all fun i =>
    moveTo i 0 == i && renameOK 10 P P (moveTo i)) = true := by decide +kernel

theorem splitP : fitsSplit 10 P 0 T = true := by decide +kernel

theorem splitT : ((List.range 12).all fun i =>
    fitsSplit 12 T i (expand T 12 i) && full 14 (expand T 12 i)) = true := by decide +kernel

end Packing.Local

namespace Network.Net
open Packing.Local
variable {V E : Type} {G : Net V E} {g h : Graph} {n i j : Nat} {x y : V}

def Model.rename (U : G.Model n h) (p : Nat → Nat) (ok : renameOK n g h p = true) :
    G.Model n g := by
  have bound : ∀ i, i < n → p i < n := by
    intro i hi
    exact of_decide_eq_true (andTrue (List.all_eq_true.mp ok i (List.mem_range.mpr hi))).1
  have both := fun i hi j hj => andTrue
    (List.all_eq_true.mp (andTrue
      (List.all_eq_true.mp ok i (List.mem_range.mpr hi))).2 j (List.mem_range.mpr hj))
  refine ⟨fun i => U.v (p i),?_,?_⟩
  · intro i j hi hj eq
    have same := U.inj (bound i hi) (bound j hj) eq
    have r := (both i hi j hj).1
    simpa [same] using r
  · intro i j hi hj e
    have r := (both i hi j hj).2
    apply U.preserve (bound i hi) (bound j hj)
    simpa [e] using r

theorem Model.at_zero (U : G.Model 10 P) (hi : i < 10) :
    ∃ W : G.Model 10 P, W.v 0 = U.v i := by
  obtain ⟨val,ok⟩ := andTrue (List.all_eq_true.mp transitive i (List.mem_range.mpr hi))
  exact ⟨U.rename _ ok,congrArg U.v (beq_iff_eq.mp val)⟩

namespace Triangle
variable (D : G.Triangle)

theorem removed (r : D.region x) (h : x ≠ D.x) : ¬D.reduced.Live x := by
  rintro ⟨e,j⟩
  obtain ⟨a,k⟩ := D.fan.at_tip r h j
  have := D.tripod.part a
  change x = Tripod.tip D.p D.q D.u D.v D.w e at k
  rcases this with ⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩
  · exact D.uO ((k.trans eq) ▸ r)
  · exact D.vO ((k.trans eq) ▸ r)
  · exact D.wO ((k.trans eq) ▸ r)

theorem neighbors (a : D.reduced.Adj D.x x) : x = D.u ∨ x = D.v ∨ x = D.w := by
  obtain ⟨e,j⟩ := a
  have ar := D.fan.at_b.mp j.left
  have k := ((D.fan.arm_ends ar).mp j.right).resolve_left j.ne.symm
  change x = Tripod.tip D.p D.q D.u D.v D.w e at k
  have := D.tripod.part ar
  grind

noncomputable def anchor (x : V) : V := by
  classical exact if x = D.u then D.x else if x = D.v then D.y else D.z

theorem anchor_info (a : D.reduced.Adj D.x x) :
    D.region (D.anchor x) ∧ G.Adj (D.anchor x) x := by
  obtain ⟨uv,uw,vw⟩ := D.separate
  rcases D.neighbors a with rfl|rfl|rfl
  · simpa [anchor] using And.intro D.xR (show G.Adj D.x D.u from ⟨_,D.xu⟩)
  · simpa [anchor,uv.symm] using And.intro D.yR (show G.Adj D.y D.v from ⟨_,D.yv⟩)
  · simpa [anchor,uw.symm,vw.symm] using And.intro D.zR (show G.Adj D.z D.w from ⟨_,D.zw⟩)

theorem anchor_inj (a : D.reduced.Adj D.x x) (b : D.reduced.Adj D.x y)
    (eq : D.anchor x = D.anchor y) : x = y := by
  have hx := D.neighbors a
  have hy := D.neighbors b
  have xy := D.xy.ne
  have yz := D.yz.ne
  have zx := D.zx.ne
  unfold anchor at eq
  grind

theorem adjacent (h : D.region x) (k : D.region y) (ne : x ≠ y) : G.Adj x y := by
  rcases h with rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl
  · contradiction
  · exact ⟨_,D.xy⟩
  · exact ⟨_,D.zx.rev⟩
  · exact ⟨_,D.xy.rev⟩
  · contradiction
  · exact ⟨_,D.yz⟩
  · exact ⟨_,D.zx⟩
  · exact ⟨_,D.yz.rev⟩
  · contradiction

theorem exterior_adj (hx : ¬D.region x) (hy : ¬D.region y)
    (a : D.reduced.Adj x y) : G.Adj x y := by
  obtain ⟨e,j⟩ := a
  exact ⟨e,(D.fan.outside hx).mp j.left,(D.fan.outside hy).mp j.right,j.ne⟩

end Triangle
end Network.Net
