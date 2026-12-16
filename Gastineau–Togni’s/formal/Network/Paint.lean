import Network.Chart

/-! Turning a list of digits into a patch of the same cost. -/
namespace Network.Net
open Packing.Local

structure Palette where
  a : Hue
  b : Hue
  c : Hue
  tri : Hue.Tri a b c

namespace Palette

def basic : Palette := ⟨.X,.Y,.Z,by unfold Hue.Tri; decide⟩

def use (P : Palette) (t : Nat) : Option Hue :=
  if t = 0 then some P.a else if t = 1 then some P.b else
    if t = 2 then some P.c else none

variable {P : Palette} {i j : Nat} {a : Hue}

theorem inj (h : P.use i = some a) (k : P.use j = some a) : i = j := by
  obtain ⟨ab,ac,bc⟩ := P.tri
  unfold use at h k
  split at h <;> split at k <;> grind

theorem blank (hi : i ≤ 3) (h : P.use i = none) : i = 3 := by
  unfold use at h
  split at h <;> grind

theorem ordinary (h : P.use i = some a) : i ≠ 3 := by
  rintro rfl
  contradiction
end Palette

variable {V E : Type} {G : Net V E} {R : V → Prop} {n : Nat} {g : Graph}
  {f h : Paint E} {c : List Nat} {e d : E} {x : V} {P : Palette}

namespace Chart
variable (D : G.Chart R n g)

/-- Exterior colors agree with one of the port slots checked by the
Boolean certificate. The second coordinate numbers the slots from 0. -/
def Fits (f : Paint E) (P : Palette) (ports : List Nat) (diff : Bool) :=
  ∀ ⦃i e⦄, i < n → G.I (D.v i) e → ¬G.Interior R e →
    ∃ j, (i,j) ∈ ports.zipIdx ∧ f e = P.use (if diff then j else 0)

def Painted (f h : Paint E) (c : List Nat) (P : Palette) :=
  (∀ ⦃e⦄, ¬G.Interior R e → h e = f e) ∧
  (∀ ⦃e⦄, G.Interior R e → (∃ x, G.I x e) ∨ h e = none →
    ∃ p, D.Row c e p ∧ h e = P.use p.2)

theorem paint (f : Paint E) (P : Palette) (ok : packing g c = true) :
    ∃ h, D.Painted f h c P := by
  classical
  let u := fun e => if found : ∃ p, D.Row c e p then P.use (Classical.choose found).2
    else some Hue.X
  let h := fun e => if G.Interior R e then u e else f e
  refine ⟨h,fun _ no => if_neg no,?_⟩
  intro e t bound
  by_cases yes : ∃ p, D.Row c e p
  · exact ⟨Classical.choose yes,Classical.choose_spec yes,by simp only [h,if_pos t,u,dif_pos yes]⟩
  rcases bound with ⟨x,i⟩ | he
  · exact False.elim (yes (D.lookup (packing_data ok).1 t i))
  · simp only [h,if_pos t,u,dif_neg yes] at he
    contradiction

variable {D} {ports : List Nat} {diff : Bool} {a : Hue}

theorem Painted.at_port (ph : D.Painted f h c P)
    (fits : D.Fits f P ports diff) (bd : boundary g c ports diff = true)
    (t : R x) (i : G.I x e) (j : G.I x d)
    (ie : G.Interior R e) (od : ¬G.Interior R d)
    (he : h e = some a) (hd : h d = some a) : False := by
  obtain ⟨k,hk,rfl⟩ := D.cover t
  obtain ⟨l,ml,col⟩ := fits hk j od
  obtain ⟨p,row,eq⟩ := ph.2 ie (.inl ⟨_,i⟩)
  rw [eq] at he
  rw [ph.1 od,col] at hd
  have same := Palette.inj he hd
  have test := List.all_eq_true.mp (List.all_eq_true.mp bd _ ml) _ row.mem
  have touch := row.touches_at hk i
  simp [touch,same] at test

theorem Painted.proper (ph : D.Painted f h c P) (ok : packing g c = true)
    (fits : D.Fits f P ports diff) (bd : boundary g c ports diff = true)
    (t : R x) : G.ProperAt h x := by
  intro e d a i j he hd
  by_cases ie : G.Interior R e
  · by_cases id : G.Interior R d
    · obtain ⟨p,rp,ep⟩ := ph.2 ie (.inl ⟨_,i⟩)
      obtain ⟨q,rq,eq⟩ := ph.2 id (.inl ⟨_,j⟩)
      rw [ep] at he
      rw [eq] at hd
      exact rp.unique rq (Palette.inj he hd) (Palette.ordinary he) ok i j
    · exact False.elim (ph.at_port fits bd t i j ie id he hd)
  · by_cases id : G.Interior R d
    · exact False.elim (ph.at_port fits bd t j i id ie hd he)
    · exact D.site.single t i j ie id

theorem Painted.hole (ph : D.Painted f h c P) (ok : packing g c = true)
    (t : G.Interior R e) (he : h e = none) :
    ∃ p, D.Row c e p ∧ p.2 = 3 := by
  obtain ⟨p,r,hp⟩ := ph.2 t (.inr he)
  exact ⟨_,r,Palette.blank (r.bound ok) (hp.symm.trans he)⟩

theorem Painted.cost (ph : D.Painted f h c P) (ok : packing g c = true) :
    ∃ l : List E, l.length ≤ c.count 3 ∧
      ∀ ⦃e⦄, G.Interior R e → h e = none → e ∈ l := by
  classical
  let edgeLabel := fun p => if yes : ∃ e, D.Row c e p then some (Classical.choose yes)
    else none
  let rows := (g.zip c).filter fun p => p.2 == 3
  refine ⟨rows.filterMap edgeLabel,?_,?_⟩
  · exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq (marked_count (packing_data ok).1))
  intro e t m
  obtain ⟨p,r,hp⟩ := ph.hole ok t m
  have yes : ∃ e, D.Row c e p := ⟨_,r⟩
  have same := (Classical.choose_spec yes).join.same r.join
  exact List.mem_filterMap.mpr ⟨_,List.mem_filter.mpr ⟨r.mem,beq_iff_eq.mpr hp⟩,
    by simp [edgeLabel,yes,same]⟩

theorem Painted.patch (ph : D.Painted f h c P) (ok : packing g c = true)
    (fits : D.Fits f P ports diff) (bd : boundary g c ports diff = true) :
    G.Patch R f h (c.count 3) := by
  refine ⟨ph.1,fun _ t => ph.proper ok fits bd t,ph.cost ok,
    fun _ t _ _ i => D.site.good (t _ i),?_⟩
  intro e d te he td hd ne
  obtain ⟨p,r,hp⟩ := ph.hole ok te he
  obtain ⟨q,s,hq⟩ := ph.hole ok td hd
  exact r.far s hp hq ok ne

/-- The buffer is internal to the named graph. Crossing the boundary
will cost at least one additional step. -/
theorem Painted.buffered (ph : D.Painted f h c P) (ok : packing g c = true)
    (fits : D.Fits f P ports diff) (buf : buffer g c ports = true)
    (te : G.Interior R e) (he : h e = none) (ix : G.I x e)
    {y : V} (ry : R y) (iy : G.I y d) (td : ¬G.Interior R d) :
    x ≠ y ∧ ¬G.Adj x y := by
  obtain ⟨k,hk,rfl⟩ := D.cover ry
  obtain ⟨l,ml,_⟩ := fits hk iy td
  have m : k ∈ ports := by
    rw [← List.zipIdx_map_fst 0 ports]
    exact List.mem_map.mpr ⟨_,ml,rfl⟩
  obtain ⟨p,r,hp⟩ := ph.hole ok te he
  obtain ⟨u,hu,bu,rfl⟩ := r.index ix
  have test := List.all_eq_true.mp buf _ r.mem
  simp [hp,List.all_eq_true] at test
  apply D.not_adj bu hk
  rcases mem_ends.mp hu with rfl | rfl
  · exact test.1 _ m
  · exact test.2 _ m

#print axioms Painted.patch
end Chart
end Network.Net
