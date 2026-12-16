import Network.PadPaint
import Network.Induction
import Network.Line

/-! General conclusion with the finite calculation as a parameter.
Network.lean supplies its closed kernel proof. -/
namespace Network.Subcubic
variable {V E : Type} {G : Subcubic V E}

theorem from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional) :
    ∃ f, G.LinePacking f ∧ G.FullEnds f ∧ G.Optimal M f := by
  have padGood : ¬G.pad.Exceptional := fun ex => ok ((exception_iff conn).mp ex)
  have solved := Net.by_table test (N.sum (tips N)) (M.sum (tips N)) (connected conn) padGood
  obtain ⟨f,p,q,h⟩ := unpad_solution N M solved
  exact ⟨f,line_iff.mpr p,q,h⟩

theorem exceptions (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ex : G.Exceptional) : ¬ ∃ f, G.LinePacking f :=
  fun ⟨f,p⟩ => obstruction N M conn ex ⟨f,line_iff.mp p⟩

#print axioms from_table
#print axioms exceptions
end Network.Subcubic
