import Weights
import PathTable

/-! Congruence for ten consecutive internal black edges. A list of
representatives is expanded to its six global color permutations. The
expanded list must have no repetitions and be closed under the swaps. -/
namespace Removable
namespace Path

def inside (i : Nat) : Prop := 0 < i ∧ i < 11
instance (i : Nat) : Decidable (inside i) := by unfold inside; infer_instance
def weights : Array Int := Data.decode 12 table
def W : Weight := fun i m => if inside i then weights.getD (4096*i+m) 0 else 0

def passed : Bool :=
  (words 12).all fun l =>
    decide (score 12 W (fun i => l.getD i Hue.red) % 8192 = 8)

theorem tested : passed = true := by native_decide

theorem residue {w : Nat → Hue} (ok : ∀ i, i+1 < 12 → w i ≠ w (i+1)) :
    score 12 W w % 8192 = 8 := by
  let u := fun i => ((List.range 12).map w).getD i Hue.red
  have hu : ∀ i < 12, u i = w i := by
    intro i hi
    simp [u,List.getD_eq_getElem?_getD,List.getElem?_range hi]
  have h := List.all_eq_true.mp tested _ (words_cover 12 w ok)
  change decide (score 12 W u % 8192 = 8) = true at h
  rw [score_eq W hu] at h
  exact of_decide_eq_true h

theorem renamed (w : Nat → Hue) (d : Hue) :
    score 12 W (d.flip ∘ w) = score 12 W w := by
  have eq (x y : Hue) : d.flip x = d.flip y ↔ x = y := by
    exact ⟨fun h => by simpa using congrArg d.flip h, fun h => congrArg _ h⟩
  unfold score
  apply congrArg (tot (List.range 12))
  funext i
  simp only [term,mask,Function.comp_apply,eq]

variable {E : Type}
def six (f : E → Hue) : List (E → Hue) :=
  [f, Hue.red.flip ∘ f, Hue.green.flip ∘ f, Hue.blue.flip ∘ f,
    Hue.red.flip ∘ (Hue.green.flip ∘ f), Hue.green.flip ∘ (Hue.red.flip ∘ f)]

theorem expanded (xs : List (E → Hue)) (e : Nat → E) :
    tot (xs.flatMap six) (fun f => score 12 W (f ∘ e)) =
    6 * tot xs (fun f => score 12 W (f ∘ e)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have assoc (d : Hue) (f : E → Hue) :
        (d.flip ∘ f) ∘ e = d.flip ∘ (f ∘ e) := rfl
    rw [List.flatMap_cons]
    simp only [six,List.cons_append,List.nil_append,tot_cons,assoc,renamed]
    omega

theorem count {X : Type} (xs : List X) (s : X → Int)
    (h : ∀ x ∈ xs, s x % 8192 = 8) :
    tot xs s % 8192 = (8*(xs.length : Int)) % 8192 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [tot_cons,List.length_cons]
    have k := ih h.2
    have q := h.1
    omega
end Path

namespace Cubic
variable {E V : Type} (G : Cubic V E)

def Chain (e : Nat → E) : Prop :=
  ∀ i, Path.inside i → G.Flanks (e i) (e (prev 12 i)) (e (nxt 12 i))

theorem chain_proper {e : Nat → E} (c : G.Chain e) {f : E → Hue} (t : G.Tait f) :
    ∀ i, i+1 < 12 → f (e i) ≠ f (e (i+1)) := by
  intro i hi
  by_cases a : i = 0
  · subst i
    obtain ⟨ne,_,⟨hl,_⟩|⟨_,hr⟩⟩ := c 1 (by decide)
    · exact G.color_ne t hl (Or.inl rfl) ne
    · exact G.color_ne t hr (Or.inr rfl) ne
  have h : Path.inside i := by unfold Path.inside; omega
  have eq : nxt 12 i = i+1 := Nat.mod_eq_of_lt hi
  have b := c i h
  rw [eq] at b
  obtain ⟨_,ne,⟨_,hr⟩|⟨hl,_⟩⟩ := b
  · exact G.color_ne t (Or.inr rfl) hr (Ne.symm ne)
  · exact G.color_ne t (Or.inl rfl) hl (Ne.symm ne)

theorem path_total {e : Nat → E} (c : G.Chain e) (xs : List (E → Hue))
    (nd : xs.Nodup) (tait : ∀ f ∈ xs, G.Tait f)
    (cl : ∀ i, Path.inside i → ∀ f ∈ xs, G.swap (e i) f ∈ xs)
    (dark : ∀ i, Path.inside i → ∀ f ∈ xs,
      ¬G.Access f (f (e i)) (G.l (e i)) (G.r (e i))) :
    tot xs (fun f => score 12 Path.W (f ∘ e)) = 0 := by
  unfold score
  rw [tot_swap xs (List.range 12) (fun f => term 12 Path.W (f ∘ e))]
  apply tot_zero
  intro i _
  by_cases active : Path.inside i
  · refine tot_cancel xs (G.swap (e i)) _ nd (G.swap_twice (e i)) (cl i active) ?_
    intro f hf
    have m : mask 12 (G.swap (e i) f ∘ e) i = mask 12 (f ∘ e) i := by
      unfold mask
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply,G.swap_fixed,G.swap_mask]
    have op := G.swap_opp (tait f hf) (dark i active f hf) (c i active)
    unfold term
    rw [m]
    simp only [Function.comp_apply,op]
    by_cases b : f (e (prev 12 i)) = f (e (nxt 12 i)) <;> simp [b]
  · apply tot_zero
    intro f _
    simp [term,Path.W,active]

theorem path_count {e : Nat → E} (c : G.Chain e) (reps : List (E → Hue))
    (nd : (reps.flatMap Path.six).Nodup)
    (tait : ∀ f ∈ reps.flatMap Path.six, G.Tait f)
    (cl : ∀ i, Path.inside i → ∀ f ∈ reps.flatMap Path.six,
      G.swap (e i) f ∈ reps.flatMap Path.six)
    (dark : ∀ i, Path.inside i → ∀ f ∈ reps.flatMap Path.six,
      ¬G.Access f (f (e i)) (G.l (e i)) (G.r (e i))) :
    1024 ∣ reps.length := by
  have z := G.path_total c _ nd tait cl dark
  rw [Path.expanded] at z
  have h := Path.count reps (fun f => score 12 Path.W (f ∘ e)) (by
    intro f hf
    have m : f ∈ reps.flatMap Path.six :=
      List.mem_flatMap.mpr ⟨f,hf,by simp [Path.six]⟩
    exact Path.residue (G.chain_proper c (tait f m)))
  omega

#print axioms path_count
end Cubic
end Removable
