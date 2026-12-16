import Network.RootInduction
import Network.Reserved

/-! Translate the strengthened result for one prescribed deficient vertex.
A pendant edge in the padded graph witnesses the missing degree. -/
namespace Network.Subcubic
variable {V E : Type} {G : Subcubic V E} {x : V}

def Avoid (G : Subcubic V E) (x : V) (f : Paint E) :=
  ∀ ⦃e y⦄, f e = none → e ∈ G.row y → y ≠ x ∧ ¬G.Adj y x

theorem root_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (small : (G.row x).length ≤ 2) :
    ∃ f, G.LinePacking f ∧ G.FullEnds f ∧ G.Optimal M f ∧ G.Avoid x f := by
  have mark : G.pad.Marked (.inl x) :=
    Classical.byContradiction (fun no => by have := full no; omega)
  obtain ⟨z,⟨e,j⟩,leaf⟩ := mark
  have pe : G.pad.Pendant (.inl x) e := ⟨_,j,leaf⟩
  obtain ⟨g,pg,mg,ag⟩ := Net.root_by_table test (N.sum (tips N)) (M.sum (tips N))
    (connected conn) pe
  refine ⟨trim g,line_iff.mpr (trim_dist pg.distant),trim_ends pg,?_,?_⟩
  · intro u pu
    obtain ⟨w,pw,_,eq⟩ := extend pu N M
    exact Nat.le_trans (trim_cost g M N) (Nat.le_trans (mg.2 _ pw.1) (Nat.le_of_eq eq))
  intro d y hd iy
  have a := ag (d := .inl d) hd (.inl y) (original.mpr iy)
  exact ⟨fun eq => a.1 (congrArg Sum.inl eq),fun adj => a.2 (old_adj.mpr adj)⟩

theorem root_colors_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (small : (G.row x).length ≤ 2)
    {r : V → List Hue} (s : G.Reserves r) {f : Paint E}
    (p : G.Proper f) (minimum : G.Optimal M f) (av : G.Avoids r f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧ G.Avoids r g ∧ G.Avoid x g := by
  let W := M.sum (tips N)
  have same : W.cost (supply r f) = M.cost f := by
    have filled : ∀ t, supply r f (.inr t) ≠ none := fun t => Option.some_ne_none (colorTip r t)
    unfold W
    rw [Catalog.cost_sum,(tips N).no_blanks _ filled,Nat.add_zero]
    rfl
  have opt : G.pad.Minimum W (supply r f) := by
    refine ⟨s.extends p av,?_⟩
    intro h ph
    rw [same]
    exact Nat.le_trans (minimum _ (proper_trim ph)) (trim_cost _ M N)
  have mark : G.pad.Marked (.inl x) :=
    Classical.byContradiction (fun no => by have := full no; omega)
  obtain ⟨z,⟨e,j⟩,leaf⟩ := mark
  have pe : G.pad.Pendant (.inl x) e := ⟨_,j,leaf⟩
  obtain ⟨g,pg,mg,pin,ag⟩ := Net.root_prescribed test (N.sum (tips N)) W
    (connected conn) pe _ opt
  refine ⟨trim g,line_iff.mpr (trim_dist pg.distant),trim_ends pg,?_,s.trim_avoids pg.1 pin,?_⟩
  · intro h ph
    exact Nat.le_trans (trim_cost g M N)
      (Nat.le_trans (mg.2 _ opt.1) (Nat.le_trans (Nat.le_of_eq same) (minimum h ph)))
  intro d y hd iy
  have a := ag (d := .inl d) hd (.inl y) (original.mpr iy)
  exact ⟨fun eq => a.1 (congrArg Sum.inl eq),fun adj => a.2 (old_adj.mpr adj)⟩

#print axioms root_colors_from_table
#print axioms root_from_table
end Network.Subcubic
