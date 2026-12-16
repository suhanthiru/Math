import Network.TriangleColor

/-! Extract the triangle to be contracted from a short alternating cycle. -/
namespace Network.Net
variable {V E C : Type} {G : Net V E} {S : G.State C}

namespace Family
variable (A : Family S)

theorem out_inj (k : C) : Function.Injective (A.ring k).out := by
  intro i j eq
  have a := (A.ring k).arm i
  rw [eq] at a
  exact (A.ring k).inj (A.unique_source a ((A.ring k).arm j))

/-- Turn any triangular ring into a contraction, placing i first. -/
noncomputable def trinode (k : C) (small : ¬5 ≤ (A.ring k).n) (i : (A.ring k).Pos) :
    G.Triangle := by
  let R := A.ring k
  have sz : R.n = 3 := by
    obtain ⟨m,hm⟩ := R.odd
    have := R.size
    change ¬ 5 ≤ R.n at small
    omega
  have eq : R.next (R.next i) = R.prev i := by
    apply Fin.ext
    simp only [Wheel.next_val,Wheel.prev_val]
    change R.toWheel.n = 3 at sz
    split <;> split <;> split <;> omega
  let j := R.next i
  let l := R.prev i
  have nxt : R.next j = l := eq
  have last : R.next l = i := R.np i
  have yz : G.Join (R.v j) (R.arc j) (R.v l) := by simpa [nxt] using R.join j
  have zx : G.Join (R.v l) (R.arc l) (R.v i) := by simpa [last] using R.join l
  have ys : G.Star (R.v j) (R.arc i) (R.arc j) (R.spoke j) := by
    simpa [j] using R.star j
  have zs : G.Star (R.v l) (R.arc j) (R.arc l) (R.spoke l) := by
    have prev : R.prev l = j := by rw [←nxt,R.pn]
    simpa [prev] using R.star l
  have diff : ∀ u v : R.Pos, R.v u ≠ R.v v → R.out u ≠ R.out v :=
    fun _ _ ne he => ne (congrArg R.v (A.out_inj k he))
  let T : G.Triangle := ⟨R.v i,R.v j,R.v l,R.arc j,R.arc l,R.arc i,
    R.spoke i,R.spoke j,R.spoke l,R.out i,R.out j,R.out l,yz,zx,R.join i,
    R.star i,ys,zs,R.outer i,R.outer j,R.outer l,
    diff _ _ (R.join i).ne,diff _ _ zx.ne.symm,diff _ _ yz.ne⟩
  exact T

/-- Without pinned leaf colors all three spokes may be interchanged.
This also handles triangles with no links or shared centers. -/
theorem short_any (M : Catalog E) (cost : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f)
    (k : C) (small : ¬5 ≤ (A.ring k).n) :
    ∃ T : G.Triangle, ∃ g, T.reduced.Proper g ∧ M.cost g ≤ M.cost S.f := by
  let i := (A.ring k).first
  let T := A.trinode k small i
  obtain ⟨U,pt,gap,_⟩ := A.initial.rotate k i
  have blank : U.f T.c = none := (congrArg U.f gap.symm).trans (U.uncolored k)
  have run := pt.runs k
  obtain ⟨g,pg,le⟩ := T.push M U.proper blank T.intC
    (run.spoke_color i) (run.spoke_color ((A.ring k).next i))
    (run.spoke_color ((A.ring k).prev i))
  exact ⟨T,g,pg,Nat.le_trans le (cost U)⟩

theorem short (M : Catalog E) (cost : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f)
    (k : C) (active : A.Interacts k) (small : ¬ 5 ≤ (A.ring k).n) :
    ∃ T : G.Triangle, ∃ g, T.reduced.Proper g ∧ M.cost g ≤ M.cost S.f ∧ G.Pinned S.f g := by
  let R := A.ring k
  obtain ⟨x,m,touch⟩ := active
  have on' : R.On x := by
    rcases touch with ⟨_,_,arm,_⟩|⟨_,_,arm,_⟩ <;> exact arm.1
  obtain ⟨i,rfl⟩ := on'
  let j := R.next i
  let l := R.prev i
  let last : R.next l = i := R.np i
  let T := A.trinode k small i
  have full : ¬ G.Leaf (R.out l) := by
    intro leaf
    have mark : A.Mark k (R.v l) := ⟨_,R.arm l,leaf⟩
    have side : R.Side (R.v l) (R.v i) := by simpa [last] using R.side l
    exact touch.elim (mark.no_direct side) (mark.no_shared side)
  have changed : ∃ (U : G.State C) (B : Family U), A.AtSpoke U k (R.v i) (R.v j) ∧
      (B.ring k).Arm (R.v i) (R.out i) ∧ B.hue k ≠ A.hue k := by
    rcases touch with d | p
    · obtain ⟨b,h⟩ := another (A.hue k)
      obtain ⟨U,B,t,_,_,keep,_⟩ := d.turn (R.side i) h
      exact ⟨U,B,keep,t.arm _ (R.arm i),by rw [t.hue]; exact h.symm⟩
    · obtain ⟨U,B,t,_,keep,_⟩ := p.turn (R.side i)
      exact ⟨U,B,keep,t.arm _ (R.arm i),by rw [t.hue]; exact p.hue.symm⟩
  obtain ⟨U,B,keep,arm,diff⟩ := changed
  have hole : U.f T.c = none := (congrArg U.f ((R.join i).same keep.hole)).trans (U.uncolored k)
  have hp : U.f T.p = some (B.hue k) := arm.hue (B.runs k) T.xu
  have hq := keep.other _ _ _ T.xy.ne.symm (R.arm j) (R.outer j)
  obtain ⟨g,pg,le,pin⟩ := T.project_pinned M U.proper hole hp hq diff full
  exact ⟨T,g,pg,Nat.le_trans le (cost U),keep.pin.trans pin⟩

theorem long_or_triangle (M : Catalog E)
    (cost : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f) :
    A.Long ∨ ∃ T : G.Triangle, ∃ g, T.reduced.Proper g ∧ M.cost g ≤ M.cost S.f ∧ G.Pinned S.f g := by
  by_cases h : A.Long
  · exact .inl h
  right
  apply Classical.byContradiction
  exact fun no => h (fun k t => Classical.byContradiction fun small => no (A.short M cost k t small))

#print axioms long_or_triangle
end Family
end Network.Net
