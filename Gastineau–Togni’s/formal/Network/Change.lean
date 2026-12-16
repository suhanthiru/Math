import Network.Adjacent

/-! Local description of the new ring after changing one spoke.
The two missing colors at the retained hole determine its new type. -/
namespace Network.Net

open Hue
variable {V E C : Type} {G : Net V E} {S T U : G.State C}
    {k l m : C} {x y z u v : V} {e d : E} {a b c : Hue} {P : V → Prop}

namespace Ring

theorem Side.neighbor {R : G.Ring} (_h : R.Side x y) (u : V)
    (different : x ≠ u) (r : Runs R S.f (S.hole k) a)
    (j : G.Join x (S.hole k) y) (t : Tri a b c)
    (miss : G.Missing S.f y c) (s : R.Side y u) (w : G.Join y e u) :
    S.f e = some b := by
  have neq : e ≠ S.hole k := by
    intro he
    subst e
    exact different (w.unique j.rev)
  obtain ⟨g,hg,ga⟩ := s.colored r w neq
  have gc : g ≠ c := fun eq => miss e w.left (eq ▸ hg)
  have gb := ((t.all g).resolve_left ga).resolve_right gc
  exact hg.trans (congrArg some gb)

end Ring
namespace Family

variable (A : Family S) (B : Family U)

def Stable (k : C) := B.ring k = A.ring k ∧ B.hue k = A.hue k

/-- Keep every old ring whose defining data remain valid. -/
theorem retain (U : G.State C) :
    ∃ B : Family U, ∀ k, Runs (A.ring k) U.f (U.hole k) (A.hue k) → A.Stable B k := by
  classical
  have pick : ∀ k, ∃ R a, Runs R U.f (U.hole k) a ∧
      (Runs (A.ring k) U.f (U.hole k) (A.hue k) → R = A.ring k ∧ a = A.hue k) := by
    intro k
    by_cases h : Runs (A.ring k) U.f (U.hole k) (A.hue k)
    · exact ⟨_,_,h,fun _ => ⟨rfl,rfl⟩⟩
    · obtain ⟨R,a,r⟩ := U.ring k
      exact ⟨R,a,r,fun hh => False.elim (h hh)⟩
  let R := fun k => Classical.choose (pick k)
  have ty := fun k => Classical.choose_spec (pick k)
  let h := fun k => Classical.choose (ty k)
  have pair := fun k => Classical.choose_spec (ty k)
  exact ⟨⟨R,h,fun k => (pair k).1⟩,fun k => (pair k).2⟩

structure Turn (k : C) (x y : V) (b : Hue) : Prop where
  hue : B.hue k = b
  side : (B.ring k).Side x y
  arm : ∀ z, (A.ring k).Arm x z → (B.ring k).Arm x z
  next : ∀ u, (A.ring k).Side x u → (B.ring k).Side x u
  across : ∀ v, (A.ring k).Arm y v → (B.ring k).Side y v
  bend : ∀ u, x ≠ u → (A.ring k).Side y u → (B.ring k).Arm y u

variable {A B}

theorem Prepared.changed (pt : A.Prepared T) (cl : G.Closed T.f a b P) :
    ∃ B : Family (T.change cl), ∀ l, (∀ x, (A.ring l).On x → ¬P x) → A.Stable B l := by
  obtain ⟨B,h⟩ := A.retain (T.change cl)
  refine ⟨B,?_⟩
  intro l alone
  apply h
  apply (pt.runs l).keep
  · intro j
    exact State.change_off cl ((A.ring l).join j).left (alone _ ⟨_,rfl⟩)
  · intro j
    exact .inr (State.change_off cl ((A.ring l).star j).r (alone _ ⟨_,rfl⟩))

theorem Prepared.turn (pt : A.Prepared T) (k : C) (t : Tri (A.hue k) b c)
    (j : G.Join x (T.hole k) y) (mx : G.Missing T.f x b) (my : G.Missing T.f y c)
    (cl : G.Closed T.f (A.hue k) b P) (px : P x) (ny : ¬P y)
    (B : Family (T.change cl)) : A.Turn B k x y b := by
  let U := T.change cl
  have ju : G.Join x (U.hole k) y := j
  have new := B.runs k
  have side := new.gap_side ju
  have old := pt.runs k
  have s := old.gap_side j
  have x' : G.Missing U.f x (A.hue k) := by simpa [U] using State.change_miss cl px mx
  have y' : G.Missing U.f y c := my.transport (fun _ i => State.change_off cl i ny)
  have hue : B.hue k = b := new.identify ju t.rotate.flip x' y'
  refine ⟨hue,side,?_,?_,?_,?_⟩
  · intro z arm
    obtain ⟨e,je⟩ := arm.adj
    apply Ring.from_color new side.onL je
    rw [State.change_at cl je.left px,arm.hue old je,hue]
    simp
  · intro u s'
    obtain ⟨e,je,he'⟩ := s'
    apply Ring.to_side new side.onL je
    intro he
    have off := (show (A.ring k).Side x u from
      ⟨e,je,he'⟩).avoid old je
    have h : U.f e = some (B.hue k) := he
    unfold U at h
    rw [State.change_at cl je.left px,hue] at h
    apply off
    simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap (A.hue k) b)) h
  · intro v g
    obtain ⟨e,je⟩ := g.adj
    apply Ring.to_side new side.onR je
    rw [State.change_off cl je.left ny,g.hue old je,hue]
    simp [t.1]
  · intro u ne g
    obtain ⟨e,je,he'⟩ := g
    have h := s.neighbor u ne old j t my
      (show (A.ring k).Side y u from ⟨e,je,he'⟩) je
    apply Ring.from_color new side.onR je
    rw [State.change_off cl je.left ny,h,hue]

/-- Only the designated color changes at an independently prepared
endpoint. This also applies to the far end of a two-spoke interchange. -/
theorem Prepared.new_hue (pt : A.Prepared T) (k : C)
    (cl : G.Closed T.f a b P) (B : Family (T.change cl))
    (ab : a ≠ b) (col : A.hue k = a ∨ A.hue k = b)
    (i : G.I x (T.hole k)) (px : P x)
    (miss : G.Missing T.f x (swap a b (A.hue k))) :
    B.hue k = swap a b (A.hue k) := by
  obtain ⟨y,j⟩ := G.other i
  let t := A.hue k
  let u := swap a b t
  have ne : t ≠ u := by
    change A.hue k ≠ swap a b (A.hue k)
    rcases col with h | h <;> rw [h] <;> simp [ab,ab.symm]
  let w := third t u
  have tri : Tri t u w := complete ne
  have my : G.Missing T.f y w := by
    rcases (pt.runs k).orders tri j with h | h
    · exact h.2
    · exact False.elim (not_missing.mpr (T.other_uses (T.uncolored k) j miss) h.2)
  have wa : w ≠ a := by
    have h1 := tri.2.1
    have h2 := tri.2.2
    unfold u at h2
    unfold t at h1 h2
    rcases col with h | h <;> simp only [h,swap_left,swap_right] at h1 h2 <;> grind
  have wb : w ≠ b := by
    have h1 := tri.2.1
    have h2 := tri.2.2
    unfold u at h2
    unfold t at h1 h2
    rcases col with h | h <;> simp only [h,swap_left,swap_right] at h1 h2 <;> grind
  have my' : G.Missing (T.change cl).f y w := by
    by_cases py : P y
    · simpa [swap_fixed wa wb] using State.change_miss cl py my
    · exact my.transport (fun _ i => State.change_off cl i py)
  have mx' : G.Missing (T.change cl).f x t := by
    simpa [t] using State.change_miss cl px miss
  exact (B.runs k).identify j tri.rotate.flip mx' my'

end Family
end Network.Net
