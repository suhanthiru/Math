import Network.PadGeometry
import Network.Obstruction

/-!
The added pendant edges can all be colored at no cost. Restricting
a packing that avoids leaves and their neighbors enforces the
original degree-three condition.
-/
namespace Network.Subcubic

variable {V E : Type} {G : Subcubic V E}
  {f : Paint E} {g : Paint (Label V E)} {t : Tip V}

def trim (g : Paint (Label V E)) : Paint E := fun e => g (.inl e)

theorem proper_trim (p : G.pad.Proper g) : G.Proper (trim g) := by
  intro x e d a i j he hd
  exact Sum.inl.inj (@p (.inl x) (.inl e) (.inl d) a (original.mpr i) (original.mpr j) he hd)

theorem trim_dist (p : G.pad.Distant g) : G.Packing (trim g) := by
  refine ⟨proper_trim p.1,?_⟩
  intro e d he hd ne x y i j h
  exact p.2 he hd (fun eq => ne (Sum.inl.inj eq)) (.inl x) (original.mpr i) (.inl y)
    (original.mpr j) (old_close.mpr h)

theorem trim_ends (p : G.pad.Packing g) : G.FullEnds (trim g) := by
  intro e x h i
  exact full (p.2 (.inl e) h (.inl x) (original.mpr i)).2.1

theorem trim_cost (g : Paint (Label V E)) (M : Catalog E) (N : Catalog V) :
    M.cost (trim g) ≤ (M.sum (tips N)).cost g := by
  rw [Catalog.cost_sum]
  exact Nat.le_add_right _ _

def Extension (G : Subcubic V E) (f : Paint E) (g : Paint (Label V E)) :=
  G.pad.Proper g ∧ trim g = f

theorem start (p : G.Proper f) : ∃ g, G.Extension f g := by
  let h : Paint (Label V E) := Sum.elim f (fun _ => none)
  refine ⟨h,?_,rfl⟩
  intro u a b c i j ha hb
  cases a with
  | inr t => contradiction
  | inl e =>
    cases b with
    | inr t => contradiction
    | inl d =>
      obtain ⟨x,rfl,ix⟩ := on_old i
      exact congrArg Sum.inl (p ix (original.mp j) ha hb)

theorem fill_spare (pg : G.pad.Proper g) (ht : g (.inr t) = none) :
    ∃ a, G.pad.Proper (Net.put g (.inr t) (some a)) := by
  by_cases act : t.2 ∈ G.spare t.1
  · obtain ⟨a,free⟩ := Net.missing_at_hole (G := G.pad) (attached act).left ht
    refine ⟨a,pg.put_some ?_⟩
    intro u i d j ne
    rcases (on_new i).2 with rfl|rfl
    · exact free _ j
    · exact False.elim (ne (G.tip_leaf t _ _ j i))
  · exact ⟨Hue.X,pg.put_some (fun _ i => False.elim (act (on_new i).1))⟩

theorem extend (p : G.Proper f) (N : Catalog V) (M : Catalog E) :
    ∃ g, G.Extension f g ∧ (∀ t, g (.inr t) ≠ none) ∧ (M.sum (tips N)).cost g = M.cost f := by
  let W := M.sum (tips N)
  obtain ⟨u,hu⟩ := start p
  obtain ⟨⟨g,pg,agree⟩,best⟩ := minimize (fun a : {v // G.Extension f v} => W.cost a.val)
    ⟨u,hu⟩
  have closed : ∀ t, g (.inr t) ≠ none := by
    intro t ht
    obtain ⟨a,pa⟩ := fill_spare pg ht
    let z := Net.put g (.inr t) (some a)
    have tz : trim z = f := by
      rw [←agree]
      funext e
      exact Net.put_off (by simp) _ _
    have sub : W.blanks z ⊆ W.blanks g := by
      intro e he
      have h := W.blank.mp he
      by_cases eq : e = .inr t
      · exact W.blank.mpr (eq.symm ▸ ht)
      rw [show z e = g e from Net.put_off eq _ _] at h
      exact W.blank.mpr h
    have no : Sum.inr t ∉ W.blanks z := by simp [z]
    have lt : W.cost z < W.cost g := Lists.strict (W.nodup_blanks z) sub (W.blank.mpr ht) no
    exact Nat.not_le_of_lt lt (best ⟨z,pa,tz⟩)
  refine ⟨g,⟨pg,agree⟩,closed,?_⟩
  rw [Catalog.cost_sum,(tips N).no_blanks _ closed,Nat.add_zero]
  exact congrArg M.cost agree

theorem extension_distant (p : G.Packing f) (h : G.Extension f g)
    (good : ∀ t, g (.inr t) ≠ none) : G.pad.Distant g := by
  refine ⟨h.1,?_⟩
  intro a b ha hb ne x i y j close
  cases a with
  | inr t => exact good t ha
  | inl e =>
    cases b with
    | inr t => exact good t hb
    | inl d =>
      obtain ⟨u,rfl,mu⟩ := on_old i
      obtain ⟨v,rfl,mv⟩ := on_old j
      have he : f e = none := by rw [←h.2]; exact ha
      have hd : f d = none := by rw [←h.2]; exact hb
      exact p.2 he hd (fun eq => ne (congrArg Sum.inl eq)) mu mv (old_close.mp close)

theorem obstruction (N : Catalog V) (M : Catalog E) (conn : G.Connected) (ex : G.Exceptional) :
    ¬ ∃ f, G.Packing f := by
  rintro ⟨f,p⟩
  obtain ⟨g,pg,closed,_⟩ := extend p.1 N M
  exact ((exception_iff conn).mpr ex).obstruction ⟨g,extension_distant p pg closed⟩

theorem unpad_solution (N : Catalog V) (M : Catalog E)
    (h : G.pad.Solved (M.sum (tips N))) :
    ∃ f, G.Packing f ∧ G.FullEnds f ∧ G.Optimal M f := by
  let W := M.sum (tips N)
  obtain ⟨u,mf⟩ := G.pad.minimum W
  obtain ⟨g,pg,cg⟩ := h u mf.1
  refine ⟨trim g,trim_dist pg.distant,trim_ends pg,?_⟩
  intro f pf
  obtain ⟨z,pz,_,eq⟩ := extend pf N M
  exact Nat.le_trans (trim_cost g M N) (Nat.le_trans cg
    (Nat.le_trans (mf.2 z pz.1) (Nat.le_of_eq eq)))

#print axioms obstruction
#print axioms unpad_solution
end Network.Subcubic
