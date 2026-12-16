import Network.Effective
import Network.Shape
import Network.Combine

/-!
The general proof from the finite table. The closed kernel check of
the table is kept separate in Network.Tests.
-/
namespace Network.Net
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {M : Catalog E} {N : Catalog V}

namespace Family.Duo
variable (K : Duo L)

theorem ordered_patch (book : CheckedTable) (B : G.Critical N M S.f) (mf : G.Minimum M S.f)
    (order : K.n ≤ K.m) : G.Patchable K.area := by
  by_cases op : K.Free
  · exact K.patchable op
  obtain ⟨F,anchor⟩ := K.numbered
  obtain ⟨ch,matching,D,ex⟩ := F.chart
  have size : (F.word.length,K.m) ∈ Packing.Dense.sizes := by
    rw [F.length]
    exact K.size op order
  exact Chart.effective_word book B (K.paid M mf) ex size (F.accepted anchor op) matching

theorem repair (book : CheckedTable) (B : G.Critical N M S.f) (mf : G.Minimum M S.f) :
    G.Patchable K.area := by
  rcases Nat.le_total K.n K.m with h|h
  · exact K.ordered_patch book B mf h
  · rw [←K.swap_area]
    exact K.swap.ordered_patch book B mf h

end Family.Duo

theorem Critical.impossible (book : CheckedTable) {f : Paint E} (B : G.Critical N M f) :
    False := by
  obtain ⟨S,A,high,keep⟩ := B.input.best
  have opt := B.input.same_cost S.proper (S.cost_le M)
  have active := B.transfer opt keep
  have long := active.long A (fun U => Nat.le_trans (U.cost_le M) (B.input.2 _ S.proper))
  exact active.fail (long.finish high opt (Catalog.fin _) (fun K => K.repair book active opt))

theorem prescribed_by_table (book : CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional) : G.Reserved M := by
  apply Classical.byContradiction
  intro h
  obtain ⟨H,f,bad⟩ := critical_of_failure N conn ok h
  exact bad.impossible book

theorem by_table (book : CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional) : G.Solved M :=
  (prescribed_by_table book N M conn ok).solved

#print axioms prescribed_by_table
#print axioms by_table
end Network.Net
