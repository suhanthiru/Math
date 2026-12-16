import Network.Cut
import Network.Reserved

/-!
Keep the ordinary colors on a set S whose deletion does not lower
the unrestricted resistance. ProperAway ignores S in the color test.
It places no restrictions on the labels on S, so the minimum cost
over these colorings is exactly the resistance after deleting S.
-/
namespace Network.Subcubic
variable {V E : Type} (G : Subcubic V E) (S : E → Prop) (M : Catalog E)

def ProperAway (f : Paint E) := ∀ ⦃x e d a⦄, e ∈ G.row x → d ∈ G.row x → ¬S e → ¬S d →
    f e = some a → f d = some a → e = d

def OffOptimal (f : Paint E) := ∀ g, G.ProperAway S g → M.cost f ≤ M.cost g

def Protected (f : Paint E) := ∀ ⦃x d e⦄, d ∈ G.row x → e ∈ G.row x → S d → f e ≠ none

def splitSet (S : E → Prop) : Label V E → Prop := Sum.elim S (fun _ => False)

variable {G S M} {f : Paint E}

theorem OffOptimal.optimal (opt : G.OffOptimal S M f) : G.Optimal M f :=
  fun g pg => opt g (fun _ _ _ _ i j _ _ he hd => pg i j he hd)

theorem OffOptimal.pad (N : Catalog V) (opt : G.OffOptimal S M f) {u : Paint (Label V E)}
    (c : (M.sum (tips N)).cost u = M.cost f) :
    G.pad.OffOptimal (splitSet S) (M.sum (tips N)) u := by
  intro g pg
  have q : G.ProperAway S (trim g) := by
    intro x e d a i j ne nd he hd
    exact Sum.inl.inj (@pg (.inl x) (.inl e) (.inl d) a (original.mpr i)
      (original.mpr j) ne nd he hd)
  rw [c]
  exact Nat.le_trans (opt _ q) (trim_cost g M N)

theorem fixed_or_nonempty (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : (¬∃ e, S e) → ¬G.Exceptional)
    (p : G.Proper f) (opt : G.OffOptimal S M f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧
      (∀ e, S e → g e = f e) ∧ G.Protected S g := by
  by_cases a : ∃ e, S e
  · obtain ⟨e,se⟩ := a
    obtain ⟨x,_,_,ix,_⟩ := G.ends e
    have active : ∃ y d, G.pad.I y d ∧ splitSet S d :=
      ⟨.inl x,.inl e,original.mpr ix,se⟩
    obtain ⟨u,⟨pu,h⟩,_,cu⟩ := extend p N M
    obtain ⟨v,pv,cv,agrees,clear⟩ :=
      Net.Split.fixed test (N.sum (tips N)) (connected conn) active pu (opt.pad N cu)
    refine ⟨trim v,line_iff.mpr (trim_dist pv.distant),trim_ends pv,?_,?_,?_⟩
    · intro g pg
      rw [cu] at cv
      exact Nat.le_trans (trim_cost v M N) (Nat.le_trans cv (opt.optimal g pg))
    · intro d sd
      exact (agrees (.inl d) sd).trans (congrFun h d)
    · intro y d s i j sd
      exact @clear (.inl y) (.inl d) (.inl s) (original.mpr i) (original.mpr j) sd
  · obtain ⟨g,pg,eg,og⟩ := from_table test N M conn (ok a)
    exact ⟨g,pg,eg,og,fun e se => False.elim (a ⟨e,se⟩),
      fun _ d _ _ _ sd => False.elim (a ⟨d,sd⟩)⟩

theorem fixed_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional)
    (p : G.Proper f) (opt : G.OffOptimal S M f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧
      (∀ e, S e → g e = f e) ∧ G.Protected S g :=
  fixed_or_nonempty test N M conn (fun _ => ok) p opt

#print axioms fixed_from_table
end Network.Subcubic
