import Network.Expansion
import Network.Paint

namespace Network.Net
open Packing.Local
variable {V E : Type} {G : Net V E} {n i j : Nat} {g h : Graph}

namespace Triangle
variable (D : G.Triangle)

/-- Interpret the split on the labels of a cubic model of the smaller graph. -/
theorem model (U : D.reduced.Model n g) (hi : i < n) (atI : U.v i = D.x)
    (fi : full n g = true) (test : fitsSplit n g i h = true) :
    Nonempty (G.Model (n+2) h) := by
  let C := corner n i
  let p := seat n g i
  let v := fun j => if C j then D.anchor (U.v (p j)) else U.v j
  have check := fun j hj => andTrue (List.all_eq_true.mp test j (List.mem_range.mpr hj))
  have check₂ := fun j hj k hk => andTrue
    (List.all_eq_true.mp (check j hj).2 k (List.mem_range.mpr hk))
  have red : ∀ j, j < n+2 → C j = true → p j < n ∧ D.reduced.Adj D.x (U.v (p j)) := by
    intro j hj cj
    have r := (check j hj).1
    change corner n i j = true at cj
    simp only [cj,if_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at r
    exact ⟨r.1,atI ▸ U.preserve hi r.1 r.2⟩
  have blue : ∀ j, j < n+2 → C j = false → j < n ∧ ¬D.region (U.v j) := by
    intro j hj cj
    have r := (check j hj).1
    change corner n i j = false at cj
    simp [cj] at r
    have neq := fun (eq : U.v j = D.x) => r.2 (U.inj r.1 hi (eq.trans atI.symm))
    exact ⟨r.1,fun t => D.removed t neq
      (U.saturated r.1 (List.all_eq_true.mp fi j (List.mem_range.mpr r.1))).1⟩
  have distinct : ∀ ⦃j k⦄, j < n+2 → k < n+2 → v j = v k → j = k := by
    intro j k hj hk eq
    unfold v at eq
    cases cj : C j <;> cases ck : C k <;> simp only [cj,ck,Bool.false_eq_true,if_false,if_true] at eq
    · exact U.inj (blue j hj cj).1 (blue k hk ck).1 eq
    · exact False.elim ((blue j hj cj).2 (eq.symm ▸ (D.anchor_info (red k hk ck).2).1))
    · exact False.elim ((blue k hk ck).2 (eq ▸ (D.anchor_info (red j hj cj).2).1))
    · have same := U.inj (red j hj cj).1 (red k hk ck).1
        (D.anchor_inj (red j hj cj).2 (red k hk ck).2 eq)
      have r := (check₂ j hj k hk).1
      change corner n i j = true at cj
      change corner n i k = true at ck
      change seat n g i j = seat n g i k at same
      simpa [cj,ck,same] using r
  refine ⟨v,distinct,?_⟩
  intro j k hj hk he
  have r := (check₂ j hj k hk).2
  change (!h.contains (edge j k) ||
    if C j then (if C k then j != k else p j == k)
    else (if C k then p k == j else g.contains (edge j k))) = true at r
  change G.Adj (v j) (v k)
  unfold v
  cases cj : C j <;> cases ck : C k <;> simp [he,cj,ck] at r ⊢
  · obtain ⟨bj,tj⟩ := blue j hj cj
    obtain ⟨bk,tk⟩ := blue k hk ck
    exact D.exterior_adj tj tk (U.preserve bj bk r)
  · have ha := (D.anchor_info (red k hk ck).2).2.rev
    rw [r] at ha
    rw [r]
    exact ha
  · have ha := (D.anchor_info (red j hj cj).2).2
    rw [r] at ha
    rw [r]
    exact ha
  · apply D.adjacent (D.anchor_info (red j hj cj).2).1 (D.anchor_info (red k hk ck).2).1
    intro eq
    exact r (distinct hj hk (by simp [v,cj,ck,eq]))

theorem expandsP (conn : G.Connected) (hp : D.reduced.Petersen) : G.Tietze := by
  obtain ⟨U⟩ := hp
  obtain ⟨i,hi,eq⟩ := U.whole fullP (by decide) (D.fan.connected conn) _
    ⟨_,D.tripod.star.l⟩
  obtain ⟨W,hw⟩ := U.at_zero hi
  exact D.model W (by decide : 0 < 10) (hw.trans eq) fullP splitP

end Triangle

include G in
theorem at_most_one (M : Catalog E) {f : Paint E} (pf : G.Proper f)
    (le : M.cost f < 2) (no : ∀ x, G.Live x → ¬G.Leaf x) : G.Packing f := by
  refine ⟨pf,?_⟩
  intro e he x ix
  obtain ⟨good,safe⟩ := (no_leaves_site no).good (show G.Live x from ⟨_,ix⟩)
  refine ⟨good,safe,?_⟩
  intro d hd ne
  have sub : [e,d] ⊆ M.blanks f := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> simp [he,hd]
  have bad : 2 ≤ M.cost f := (Lists.size (by simp [ne]) sub).1
  omega

theorem Model.solved (U : G.Model n g) (fi : full n g = true) (pos : 0 < n)
    (conn : G.Connected) {c : List Nat} (ok : packing g c = true) (M : Catalog E) :
    G.Solved M := by
  intro f pf
  by_cases le : M.cost f < 2
  · exact ⟨f,at_most_one M pf le (fun _ => U.no_leaf fi pos conn),Nat.le_refl _⟩
  let D := U.chart fi pos conn
  let blank := fun _ : E => some Hue.X
  obtain ⟨h,ph⟩ := D.paint blank Palette.basic ok
  have fits : D.Fits blank Palette.basic [] false := fun _ e _ _ t =>
    False.elim (t (G.every_edge e))
  have P := ph.patch ok fits (by simp [boundary])
  have bound := P.increase M
  have zero : M.cost blank = 0 := by simp [Catalog.cost,Catalog.blanks,blank]
  have ct := (packing_data ok).2.1
  refine ⟨h,⟨P.proper_all ?_,?_⟩,by omega⟩
  · intro x hx e d a i
    exact False.elim (hx ⟨_,i⟩)
  · intro e he x i
    obtain ⟨good,safe⟩ := P.safe (G.every_edge _) he x i
    exact ⟨good,safe,fun d hd ne => P.far (G.every_edge _) he (G.every_edge _) hd ne x i⟩

namespace Triangle
variable (D : G.Triangle)

theorem expandsT (conn : G.Connected) (ht : D.reduced.Tietze) (M : Catalog E) : G.Solved M := by
  obtain ⟨U⟩ := ht
  obtain ⟨i,hi,eq⟩ := U.whole fullT (by decide) (D.fan.connected conn) _
    ⟨_,D.tripod.star.l⟩
  obtain ⟨fit,fi⟩ := andTrue (List.all_eq_true.mp splitT i (List.mem_range.mpr hi))
  obtain ⟨W⟩ := D.model U hi eq fullT fit
  obtain ⟨c,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp expandedTietze i (List.mem_range.mpr hi))
  exact W.solved fi (by decide) conn (andTrue h).1 M

#print axioms expandsP
#print axioms expandsT
end Triangle
end Network.Net
