import Network.RootLayout
import Network.Combine

/-! After the rooted selection, any remaining dense-pair patch lies
entirely outside the closed neighborhood of the root. -/
namespace Network.Net
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S}
  {H : Catalog C} {M : Catalog E} {x : V} {e : E}

def Avoid (G : Net V E) (x : V) (f : Paint E) :=
  ∀ ⦃d⦄, f d = none → ∀ y, G.I y d → G.Away x y

def RootSolution (G : Net V E) (M : Catalog E) (x : V) (f : Paint E) :=
  ∃ g, G.Packing g ∧ G.Minimum M g ∧ G.Pinned f g ∧ G.Avoid x g

def RootReserved (G : Net V E) (M : Catalog E) (x : V) :=
  ∀ f, G.Minimum M f → G.RootSolution M x f

namespace Family.Long
variable (L : A.Long)

theorem finish_root (H : Catalog C) (high : A.High) (mf : G.Minimum M S.f) (pe : G.Pendant x e)
    (big : ∀ k, (A.ring k).On x → 5 ≤ (A.ring k).n) (settled : A.Settled x)
    (all : ∀ K : Duo L, (∀ y, K.area y → G.Away x y) → G.Patchable K.area) :
    G.RootSolution M x S.f := by
  obtain ⟨distant,f,sol,extra⟩ := L.rooted_selection high mf pe big settled
  have own : ∀ k, ¬L.layout.SetAside k → (f k).1 = k := fun k h => (sol.correct k h).1
  let F := fun k => A.arc (f k)
  have has : ∀ k, ¬L.layout.SetAside k → (A.ring k).Has (F k) := by
    intro k h
    have ha := A.has_arc (f k)
    rw [own k h] at ha
    exact ha
  obtain ⟨T,pt,done⟩ := A.place F _ has H.all
  have p : Pending L M T.f := by
    apply L.pending high mf (Nat.le_refl _) H pt
    · intro k wk
      rw [done k (H.mem k) wk]
      exact L.safe (sol.correct k wk).2
    intro k l ne wk wl
    rw [done k (H.mem k) wk,done l (H.mem l) wl]
    exact L.far (by rw [own k wk,own l wl]; exact ne) (sol.no_conflict wk wl)
  have away : G.Avoid x T.f := by
    intro d hd y iy
    obtain ⟨k,rfl⟩ := T.covers _ hd
    by_cases a : L.layout.SetAside k
    · obtain ⟨K,h⟩ := L.duo high a
      exact distant K y (K.interior h (pt.runs _).has _ iy)
    rw [done k (H.mem k) a] at iy
    obtain ⟨q,hq,rfl⟩ := L.hit (s := f k) iy
    exact extra _ a _ hq
  obtain ⟨⟨g,pg,ag⟩,best⟩ := minimize (fun v : {w // Pending L M w ∧ G.Avoid x w} =>
    (G.badList v.val M).length) ⟨T.f,p,away⟩
  refine ⟨g,⟨pg.opt.1,?_⟩,pg.opt,pg.pinned,ag⟩
  intro d hd y iy
  obtain ⟨a,b⟩ := pg.safe hd y iy
  refine ⟨a,b,?_⟩
  intro l hl ne z iz close
  have bad : G.Bad g d := ⟨hd,l,hl,ne,fun h => h _ iy _ iz close⟩
  obtain ⟨K,t⟩ := pg.remaining bad
  obtain ⟨h,patch⟩ := all K (distant K) _ (pg.common K)
  obtain ⟨ph,smaller⟩ := pg.repair patch bad t
  apply Nat.not_le_of_lt smaller
  apply best ⟨h,ph,?_⟩
  intro u hu z j
  by_cases r : G.Interior K.area u
  · exact distant K _ (r _ j)
  rw [patch.agree r] at hu
  exact ag hu _ j

#print axioms finish_root
end Family.Long
end Network.Net
