import Network.Polygon
import Packing.Exceptions

/-!
A packing on a host graph would restrict to any copy of a named
graph. This connects the negative edge-list calculations to the
incidence model. No degree condition is needed on special endpoints.
-/
namespace Packing.Local

def normal (n : Nat) (g : Graph) :=
  g.all fun e => decide (e.1 < e.2 ∧ e.2 < n)

theorem normalP : normal 10 P = true := by decide +kernel
theorem normalT : normal 12 T = true := by decide +kernel

end Packing.Local

namespace Network.Net
open Packing.Local

variable {V E : Type} (G : Net V E)

/-- Three matchings and separation of the fourth color, with no
maximal-degree or minimum-cardinality hypothesis. -/
def Distant (f : Paint E) := G.Proper f ∧
  ∀ ⦃e d⦄, f e = none → f d = none → e ≠ d → G.Far e d

variable {G} {f : Paint E} {x y : V} {e d : E}

theorem Packing.distant (p : G.Packing f) : G.Distant f :=
  ⟨p.1,fun _ _ h k ne _ i => (p.2 _ h _ i).2.2 _ k ne⟩

def digit : Option Hue → Nat
  | .some .X => 0
  | .some .Y => 1
  | .some .Z => 2
  | .none => 3

theorem digit_inj : Function.Injective digit := by
  rintro (_|(_|_|_)) (_|(_|_|_)) <;> simp [digit]

theorem digit_lt (t) : digit t < 4 := by
  rcases t with _|(_|_|_) <;> decide

namespace Model
variable {n : Nat} {g : Graph} {s t : Edge} {i j : Nat}
  (U : G.Model n g)

theorem valid (ng : normal n g = true) (hs : s ∈ g) : s.1 < s.2 ∧ s.2 < n :=
  of_decide_eq_true (List.all_eq_true.mp ng _ hs)

theorem ends_lt (ng : normal n g = true) (hs : s ∈ g) (m : i ∈ Packing.Local.ends s) :
    i < n := by
  obtain ⟨a,b⟩ := valid ng hs
  rcases mem_ends.mp m with rfl|rfl <;> omega

def Realizes (s : Edge) (e : E) := G.Join (U.v s.1) e (U.v s.2)

theorem actual (ng : normal n g = true) (hs : s ∈ g) : ∃ e, U.Realizes s e := by
  obtain ⟨a,b⟩ := valid ng hs
  have he : edge s.1 s.2 ∈ g := by rw [edge,if_pos (Nat.le_of_lt a)]; exact hs
  exact U.preserve (Nat.lt_trans a b) b he

theorem far2_of (hi : i < n) (hj : j < n) (ne : U.v i ≠ U.v j)
    (no : ¬ G.Adj (U.v i) (U.v j)) : far2 g i j = true := by
  simp [far2]
  exact ⟨fun h => ne (congrArg _ h),fun h => no (U.preserve hi hj h)⟩

theorem far3_of (ng : normal n g = true) (hi : i < n) (hj : j < n)
    (no : ¬G.Close (U.v i) (U.v j)) : far3 g i j = true := by
  rw [far3,Bool.and_eq_true,List.all_eq_true]
  refine ⟨U.far2_of hi hj (fun h => no (.inl h)) (fun a => no (.inr (.inl a))),?_⟩
  intro r hr
  rw [Bool.or_eq_true,Bool.not_eq_true']
  by_cases h : touches r i = true
  · right
    apply List.all_eq_true.mpr
    intro k hk
    have close : U.v i = U.v k ∨ G.Adj (U.v i) (U.v k) := by
      obtain ⟨e,z⟩ := U.actual ng hr
      have jn : G.Join (U.v r.1) e (U.v r.2) := z
      rcases mem_ends.mp (touched.mp h) with rfl|rfl <;> rcases mem_ends.mp hk with rfl|rfl
      · exact .inl rfl
      · exact .inr ⟨_,jn⟩
      · exact .inr ⟨_,jn.rev⟩
      · exact .inl rfl
    apply U.far2_of (ends_lt ng hr hk) hj
    · intro eq
      rw [eq] at close
      exact no (close.imp_right Or.inl)
    · intro a
      rcases close with eq|b
      · rw [←eq] at a
        exact no (.inr (.inl a))
      · exact no (.inr (.inr ⟨_,b,a⟩))
  · exact .inl (Bool.eq_false_iff.mpr h)

variable {U}

theorem Realizes.inc (r : U.Realizes s e) (im : i ∈ Packing.Local.ends s) :
    G.I (U.v i) e := by
  rcases mem_ends.mp im with rfl|rfl
  · exact Join.left r
  · exact Join.right r

theorem Realizes.different (r : U.Realizes s e) (u : U.Realizes t d)
    (ng : normal n g = true) (hs : s ∈ g) (ht : t ∈ g) (ne : s ≠ t) : e ≠ d := by
  rintro rfl
  obtain ⟨a,b⟩ := valid ng hs
  obtain ⟨c,l⟩ := valid ng ht
  have h1 := Join.all r (Join.left u)
  have h2 := Join.all r (Join.right u)
  have st : t.1 = s.1 ∨ t.1 = s.2 :=
    h1.imp (U.inj (by omega) (by omega)) (U.inj (by omega) (by omega))
  have ts : t.2 = s.1 ∨ t.2 = s.2 :=
    h2.imp (U.inj (by omega) (by omega)) (U.inj (by omega) (by omega))
  exact ne (Prod.ext (by omega) (by omega))

theorem Realizes.check (r : U.Realizes s e) (u : U.Realizes t d)
    (ng : normal n g = true) (hs : s ∈ g) (ht : t ∈ g) (ne : s ≠ t) (p : G.Distant f) :
    pairOK g (s,digit (f e)) (t,digit (f d)) = true := by
  have diff := r.different u ng hs ht ne
  by_cases same : digit (f e) = digit (f d)
  · have eq := digit_inj same
    cases he : f e with
    | none =>
      have hd := eq.symm.trans he
      have far := p.2 he hd diff
      have test : ((Packing.Local.ends s).all fun i =>
          (Packing.Local.ends t).all fun j => far3 g i j) = true :=
        List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr fun j hj =>
          U.far3_of ng (ends_lt ng hs hi) (ends_lt ng ht hj) (far _ (r.inc hi) _ (u.inc hj)))
      rw [hd]
      exact test
    | some a =>
      have hd := eq.symm.trans he
      have dis : disjoint s t = true :=
        apart_edges (fun _ hi hj => diff (p.1 (r.inc hi) (u.inc hj) he hd))
      cases a <;> simp [hd,digit,pairOK,dis]
  · simp [pairOK,same]

theorem pull (U : G.Model n g) (ng : normal n g = true) (p : G.Distant f) :
    ∃ a, IsPacking g a := by
  classical
  let a := fun s => if h : s ∈ g then digit (f (Classical.choose (U.actual ng h))) else 0
  refine ⟨a,?_,?_⟩
  · intro s hs
    unfold a
    rw [dif_pos hs]
    exact digit_lt _
  · intro s hs t ht ne
    unfold a
    rw [dif_pos hs,dif_pos ht]
    exact (Classical.choose_spec (U.actual ng hs)).check
      (Classical.choose_spec (U.actual ng ht)) ng hs ht ne p

end Model

theorem Exceptional.obstruction (h : G.Exceptional) : ¬∃ f, G.Distant f := by
  rintro ⟨f,p⟩
  rcases h with hp|ht
  · obtain ⟨U⟩ := hp
    exact petersen (U.pull normalP p)
  · obtain ⟨U⟩ := ht
    exact tietze (U.pull normalT p)

#print axioms Exceptional.obstruction
end Network.Net
