import Network.Disjoint

/-! Local geometry in the ambient graph, independent of starting points
or orientations of the cycles. -/
namespace Network.Net

variable {V E C : Type} {G : Net V E} {S T : G.State C}
  {x y z u v : V} {e d : E} {a b c : Hue} {k l : C}

namespace Ring

variable (R : G.Ring)

def Side (x y : V) := ∃ e, G.Join x e y ∧ R.Has e
def Arm (x z : V) := R.On x ∧ ∃ e, G.Join x e z ∧ ¬R.Has e
def Apart (x z : V) := x ≠ z ∧ ∃ y, R.Side x y ∧ R.Side y z

theorem side (i : R.Pos) : R.Side (R.v i) (R.v (R.next i)) := ⟨_,R.join i,i,rfl⟩

theorem arm (i : R.Pos) : R.Arm (R.v i) (R.out i) :=
  ⟨⟨_,rfl⟩,_,R.outer i,R.not_arc i⟩

theorem out_edge (i : R.Pos) (h : G.I (R.v i) e) (off : ¬R.Has e) : e = R.spoke i :=
  (((R.star i).all _ h).resolve_left (fun he => off ⟨_,he.symm⟩)).resolve_left
    (fun he => off ⟨_,he.symm⟩)

theorem on_not_leaf (h : R.On x) : ¬G.Leaf x := by
  obtain ⟨i,rfl⟩ := h
  exact (R.star i).not_leaf

variable {R}

theorem Side.rev (h : R.Side x y) : R.Side y x := by
  obtain ⟨e,j,p⟩ := h
  exact ⟨e,j.rev,p⟩

theorem Side.onL (h : R.Side x y) : R.On x := by
  obtain ⟨_,j,h⟩ := h
  exact R.has_on h j.left

theorem Side.onR (h : R.Side x y) : R.On y := h.rev.onL

theorem Side.ne (h : R.Side x y) : x ≠ y := by
  obtain ⟨_,j,_⟩ := h
  exact j.ne

theorem Side.locate (h : R.Side x y) :
    ∃ i, (R.v i = x ∧ R.v (R.next i) = y) ∨ (R.v i = y ∧ R.v (R.next i) = x) := by
  obtain ⟨_,j,⟨i,rfl⟩⟩ := h
  have n := R.join i
  refine ⟨i,?_⟩
  rcases n.all j.left with eq | eq
  · subst x
    exact .inl ⟨rfl,j.unique n⟩
  · subst x
    exact .inr ⟨j.unique n.rev,rfl⟩

theorem Side.mem (h : R.Side x y) (j : G.Join x e y) : R.Has e := by
  obtain ⟨_,k,m⟩ := h
  exact (k.same j) ▸ m

theorem Apart.rev (h : R.Apart x z) : R.Apart z x := by
  obtain ⟨ne,y,i,j⟩ := h
  exact ⟨ne.symm,y,j.rev,i.rev⟩

theorem Arm.ne (h : R.Arm x z) : x ≠ z := by
  obtain ⟨_,_,j,_⟩ := h
  exact j.ne

theorem Arm.off (h : R.Arm x z) (j : G.Join x e z) : ¬R.Has e := by
  obtain ⟨_,_,u,t⟩ := h
  exact (u.same j) ▸ t

theorem Arm.unique (h : R.Arm x z) (g : R.Arm x y) : z = y := by
  obtain ⟨⟨i,rfl⟩,e,j,o⟩ := h
  obtain ⟨_,d,k,n⟩ := g
  have eq := (R.out_edge i j.left o).trans (R.out_edge i k.left n).symm
  subst d
  exact k.unique j

theorem Arm.not_side (h : R.Arm x z) : ¬R.Side x z := by
  rintro ⟨e,j,m⟩
  exact h.off j m

theorem Arm.adj (h : R.Arm x z) : G.Adj x z := by
  obtain ⟨_,e,j,_⟩ := h
  exact ⟨e,j⟩

theorem Arm.not_leaf (h : R.Arm x z) : ¬G.Leaf x := R.on_not_leaf h.1

theorem Arm.hue (h : R.Arm x z) (run : Runs R S.f (S.hole k) a)
    (j : G.Join x e z) : S.f e = some a := by
  obtain ⟨i,eq⟩ := h.1
  subst x
  rw [R.out_edge i j.left (h.off j)]
  exact run.spoke_color i

theorem Side.avoid (h : R.Side x y) (run : Runs R S.f (S.hole k) a)
    (j : G.Join x e y) : S.f e ≠ some a := by
  obtain ⟨i,rfl⟩ := h.mem j
  exact run.avoid i

theorem Side.colored (h : R.Side x y) (run : Runs R S.f (S.hole k) a)
    (j : G.Join x e y) (ne : e ≠ S.hole k) : ∃ t, S.f e = some t ∧ t ≠ a := by
  cases he : S.f e with
  | none =>
    obtain ⟨i,hg⟩ := h.mem j
    exact False.elim (ne (hg.symm.trans (run.only i (hg.symm ▸ he))))
  | some t => exact ⟨t,rfl,fun ht => h.avoid run j (ht ▸ he)⟩

theorem from_color (run : Runs R S.f (S.hole k) a) (onx : R.On x)
    (j : G.Join x e y) (he : S.f e = some a) : R.Arm x y := by
  refine ⟨onx,e,j,?_⟩
  rintro ⟨i,rfl⟩
  exact run.avoid i he

theorem to_side (run : Runs R S.f (S.hole k) a) (onx : R.On x)
    (j : G.Join x e y) (he : S.f e ≠ some a) : R.Side x y := by
  refine ⟨e,j,?_⟩
  apply Classical.byContradiction
  intro h
  exact he (Arm.hue (show R.Arm x y from ⟨onx,_,j,h⟩) run j)

end Ring

namespace Family
variable (A : Family S)

def Outside (v : V) := ∀ k, ¬(A.ring k).On v

theorem owner (h : (A.ring k).On x) (g : (A.ring l).On x) : k = l := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,hj⟩ := g
  exact Classical.byContradiction fun ne =>
    (A.runs k).disjoint (A.runs l) ne i j hj.symm

theorem other_arm (h : (A.ring k).Arm x y) (on' : (A.ring l).On y) :
    (A.ring l).Arm y x := by
  obtain ⟨hx,e,j,off⟩ := h
  refine ⟨on',e,j.rev,?_⟩
  intro has
  have eq := A.owner hx ((A.ring l).has_on has j.left)
  exact off (eq.symm ▸ has)

theorem same_type (h : (A.ring k).Arm x y) (on' : (A.ring l).On y) :
    A.hue k = A.hue l := by
  obtain ⟨e,j⟩ := h.adj
  exact Option.some.inj ((h.hue (A.runs k) j).symm.trans
    ((A.other_arm h on').hue (A.runs l) j.rev))

theorem shared_out (h : (A.ring k).Arm x z) (g : (A.ring l).Arm y z)
    (ne : x ≠ y) : A.Outside z := by
  intro m onz
  exact ne ((A.other_arm h onz).unique (A.other_arm g onz))

theorem diff_type (h : (A.ring k).Arm x z) (g : (A.ring l).Arm y z)
    (ne : x ≠ y) : A.hue k ≠ A.hue l := by
  obtain ⟨e,j⟩ := h.adj
  obtain ⟨d,w⟩ := g.adj
  apply Proper.diff S.proper j.right w.right _ (h.hue (A.runs k) j) (g.hue (A.runs l) w)
  rintro rfl
  exact ne (w.rev.unique j.rev)

theorem diff_cycle (h : (A.ring k).Arm x z) (g : (A.ring l).Arm y z)
    (ne : x ≠ y) : k ≠ l := fun eq => A.diff_type h g ne (congrArg A.hue eq)

theorem leaf_out (leaf : G.Leaf z) : A.Outside z :=
  fun j on' => (A.ring j).on_not_leaf on' leaf

theorem unique_source (h : (A.ring k).Arm x z) (g : (A.ring k).Arm y z) :
    x = y := Classical.byContradiction fun ne => A.diff_cycle h g ne rfl

end Family
end Network.Net
