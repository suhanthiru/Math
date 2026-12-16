import Network.Conclusion

/-!
Colors reserved at vertices of degree below three. The length and
nodup conditions express precisely a set of 3-degree(x) colors.
The starting coloring must be minimum without the reservations.
-/
namespace Network.Subcubic
variable {V E : Type} (G : Subcubic V E) (r : V → List Hue)

def Avoids (f : Paint E) :=
  ∀ ⦃x e a⦄, e ∈ G.row x → a ∈ r x → f e ≠ some a

def Reserves := (∀ x, (r x).length = 3-(G.row x).length) ∧ ∀ x, (r x).Nodup

def colorTip (t : Tip V) : Hue :=
  if h : t.2.val < (r t.1).length then (r t.1)[t.2.val] else .X

def supply (f : Paint E) : Paint (Label V E) :=
  Sum.elim f (fun t => some (colorTip r t))

variable {G r} {f : Paint E} {x : V} {i j : Fin 3}

theorem Reserves.index (s : G.Reserves r) :
    i ∈ G.spare x ↔ i.val < (r x).length := by
  have test : ∀ n : Fin 4, ∀ z : Fin 3,
      z ∈ (Catalog.fin 3).all.take n.val ↔ z.val < n.val := by decide
  rw [s.1 x]
  exact test ⟨3-(G.row x).length,by omega⟩ i

theorem Reserves.color (s : G.Reserves r) (h : i ∈ G.spare x) :
    colorTip r (x,i) = (r x)[i.val]'(s.index.mp h) := dif_pos (s.index.mp h)

theorem Reserves.inject (s : G.Reserves r) (a : i ∈ G.spare x) (b : j ∈ G.spare x)
    (eq : colorTip r (x,i) = colorTip r (x,j)) : i = j := by
  rw [s.color a,s.color b] at eq
  have nd : List.Pairwise (· ≠ ·) (r x) := s.2 x
  have ha := s.index.mp a
  have hb := s.index.mp b
  have left : ¬ i.val < j.val := fun lt => List.pairwise_iff_getElem.mp nd _ _ ha hb lt eq
  have right : ¬ j.val < i.val := fun lt => List.pairwise_iff_getElem.mp nd _ _ hb ha lt eq.symm
  exact Fin.ext (by omega)

theorem Reserves.miss (s : G.Reserves r) (av : G.Avoids r f) {e : E}
    (a : i ∈ G.spare x) (he : e ∈ G.row x) : f e ≠ some (colorTip r (x,i)) := by
  rw [s.color a]
  exact av he (List.get_mem _ ⟨_,s.index.mp a⟩)

theorem Reserves.extends (s : G.Reserves r) (p : G.Proper f) (av : G.Avoids r f) :
    G.pad.Proper (supply r f) := by
  intro u e d c a b he hd
  cases u with
  | inr t => exact new_leaf a b
  | inl v =>
    cases e with
    | inl e =>
      cases d with
      | inl d => exact congrArg Sum.inl (p (original.mp a) (original.mp b) he hd)
      | inr t =>
        obtain ⟨x,i⟩ := t
        obtain ⟨rfl,h⟩ : v = x ∧ i ∈ G.spare v := port.mp b
        exact False.elim (s.miss av h (original.mp a) (he.trans hd.symm))
    | inr t =>
      obtain ⟨x,i⟩ := t
      obtain ⟨rfl,h⟩ : v = x ∧ i ∈ G.spare v := port.mp a
      cases d with
      | inl d => exact False.elim (s.miss av h (original.mp b) (hd.trans he.symm))
      | inr t =>
        obtain ⟨y,j⟩ := t
        obtain ⟨eq,k⟩ := port.mp b
        dsimp at eq k
        subst y
        have same := s.inject h k (Option.some.inj (he.trans hd.symm))
        rw [same]

theorem Reserves.trim_avoids (s : G.Reserves r) {g : Paint (Label V E)}
    (pg : G.pad.Proper g) (pin : G.pad.Pinned (supply r f) g) : G.Avoids r (trim g) := by
  intro x e a i m he
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp m
  have n : (r x).length ≤ 3 := by rw [s.1]; omega
  let t : Tip V := (x,⟨j.val,Nat.lt_of_lt_of_le j.isLt n⟩)
  have ht : t.2 ∈ G.spare t.1 := s.index.mpr j.isLt
  have ha : colorTip r t = a := (s.color ht).trans hj
  have col : g (.inr t) = some a :=
    (pin (attached ht).right (G.tip_leaf t)).trans (congrArg some ha)
  have eq := @pg (.inl x) (.inl e) (.inr t) a (original.mpr i) (attached ht).left he col
  contradiction

theorem prescribed_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional) (s : G.Reserves r)
    (p : G.Proper f) (minimum : G.Optimal M f) (av : G.Avoids r f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧ G.Avoids r g := by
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
  have safe : ¬G.pad.Exceptional := fun ex => ok ((exception_iff conn).mp ex)
  obtain ⟨g,pg,cost,pin⟩ :=
    Net.prescribed_by_table test (N.sum (tips N)) W (connected conn) safe _ opt
  refine ⟨trim g,line_iff.mpr (trim_dist pg.distant),trim_ends pg,?_,s.trim_avoids pg.1 pin⟩
  intro h ph
  rw [same] at cost
  exact Nat.le_trans (trim_cost g M N) (Nat.le_trans cost (minimum h ph))

#print axioms prescribed_from_table
end Network.Subcubic
