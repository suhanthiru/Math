import Network.Short
import Network.RootRank

/-! A triangle carrying the distinguished mark need not interact with any
other defect. Three turns restore the prescribed color and permit a
contraction keeping every pin. -/
namespace Network.Net.Family
open Hue
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S}
  {x y z : V} {e : E} {b : Hue} {k : C}

private theorem temporary (arm : (A.ring k).Arm x z) (j : G.Join x e z) (leaf : G.Leaf z)
    (side : (A.ring k).Side x y) (ne : A.hue k ≠ b) :
    ∃ (U : G.State C) (B : Family U), A.Turn B k x y b ∧ G.Join x (U.hole k) y ∧
      (∀ p d, G.I p d → G.Leaf p → d ≠ e → U.f d = S.f d) ∧
      ∀ p q d, p ≠ x → (A.ring k).Arm p q → G.Join p d q → U.f d = some (A.hue k) := by
  obtain ⟨T,pt,gap,mx,my,_⟩ := A.initial.at_edge k side (complete ne)
  have old := arm.hue (pt.runs k) j
  have cl := Closed.edge T.proper j old mx (leaf.miss j.right old ne)
  obtain ⟨B,_⟩ := pt.changed cl
  have yz : y ≠ z := fun h => side.onR.elim (fun i hi =>
    (A.ring k).on_not_leaf ⟨i,hi.trans h⟩ leaf)
  have turn := pt.turn k (complete ne) gap mx my cl (.inl rfl)
    (fun h => h.elim side.ne.symm yz) B
  refine ⟨_,B,turn,gap,?_,?_⟩
  · intro p d i l nd
    have off : ¬ (p = x ∨ p = z) := by
      rintro (rfl|rfl)
      · exact arm.not_leaf l
      exact nd (l _ _ i j.right)
    exact (State.change_off cl i off).trans (pt.pinned i l)
  · intro p q d nx h j'
    have nz : p ≠ z := fun he => h.not_leaf (he.symm ▸ leaf)
    rw [State.change_off cl j'.left (fun h => h.elim nx nz)]
    exact h.hue (pt.runs k) j'

theorem marked_triangle (A : Family S) (M : Catalog E)
    (cost : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f)
    (k : C) (small : ¬ 5 ≤ (A.ring k).n) (m : A.Mark k x) :
    ∃ T : G.Triangle, ∃ g, T.reduced.Proper g ∧ M.cost g ≤ M.cost S.f ∧ G.Pinned S.f g := by
  let R := A.ring k
  obtain ⟨z,arm,leaf⟩ := m
  obtain ⟨i,rfl⟩ := arm.1
  let j := R.next i
  let l := R.prev i
  let T := A.trinode k small i
  have mark : A.Mark k (R.v i) := ⟨z,arm,leaf⟩
  have full : ¬ G.Leaf T.w := by
    intro bad
    have side : R.Side (R.v l) (R.v i) := by simpa [l] using R.side l
    exact mark.no_mark side.rev ⟨_,R.arm l,bad⟩
  have lx : G.Leaf (R.out i) := (arm.unique (R.arm i)) ▸ leaf
  obtain ⟨b,ab⟩ := another (A.hue k)
  let c := third (A.hue k) b
  have tri : Tri (A.hue k) b c := complete ab
  obtain ⟨U,B,t,_,p,_⟩ := temporary (A := A) (R.arm i) (R.outer i) lx (R.side i) ab
  have bc : B.hue k ≠ c := t.hue.symm ▸ tri.2.2
  obtain ⟨W,D,u,_,q,_⟩ := temporary (A := B) (t.arm _ (R.arm i)) (R.outer i) lx t.side bc
  have ca : D.hue k ≠ A.hue k := u.hue.symm ▸ tri.2.1.symm
  have h := t.across _ (R.arm j)
  have off : R.v i ≠ R.out j := by
    intro eq
    exact (R.arm j).not_side (eq ▸ (R.side i).rev)
  have ret := u.bend _ off h
  obtain ⟨V',F,v,gap,r,rest⟩ := temporary (A := D) (u.arm _ (t.arm _ (R.arm i)))
    (R.outer i) lx u.side ca
  have same : V'.f T.p = some (A.hue k) :=
    ((v.arm _ (u.arm _ (t.arm _ (R.arm i)))).hue (F.runs k) T.xu).trans (congrArg some v.hue)
  have other : V'.f T.q = some (D.hue k) := rest _ _ _ T.xy.ne.symm ret (R.outer j)
  have hole : V'.f T.c = none := (congrArg V'.f ((R.join i).same gap)).trans (V'.uncolored k)
  have keep : G.Pinned S.f V'.f := by
    intro y d a l
    by_cases dh : d = T.p
    · subst d
      exact same.trans ((R.arm i).hue (A.runs k) T.xu).symm
    exact (r _ _ a l dh).trans ((q _ _ a l dh).trans (p _ _ a l dh))
  obtain ⟨g,pg,le,pin⟩ := T.project_pinned M V'.proper hole same other ca.symm full
  exact ⟨T,g,pg,Nat.le_trans le (cost V'),keep.trans pin⟩

#print axioms marked_triangle
end Network.Net.Family
