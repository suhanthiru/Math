/- Lean 4.8 core. A five-set is indexed once, e.g. by its increasing tuple.
   Its edge word has 10 bits. No generated graph or proof log is assumed. -/
namespace Ramsey

abbrev Word := Fin 10 → Bool
def Mono (w : Word) : Prop := ∃ c : Bool, ∀ i, w i = c
def TwoClauses (w : Word) : Prop :=
  (∃ i, w i = true) ∧ (∃ j, w j = false)

theorem sat_iff (w : Word) : TwoClauses w ↔ ¬ Mono w := by
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ⟨c, hc⟩
    have eq := (hc i).trans (hc j).symm
    rw [hi, hj] at eq
    contradiction
  · intro h
    constructor
    · apply Classical.byContradiction
      intro h'
      apply h
      refine ⟨false, fun i => ?_⟩
      cases hi : w i with
      | false => rfl
      | true => exact False.elim (h' ⟨i, hi⟩)
    · apply Classical.byContradiction
      intro h'
      apply h
      refine ⟨true, fun i => ?_⟩
      cases hi : w i with
      | false => exact False.elim (h' ⟨i, hi⟩)
      | true => rfl

def AtMostOne {ι : Type} (bad : ι → Prop) : Prop :=
  ∀ i j, bad i → bad j → i = j

/-- Restricting to a family of distinct five-sets preserves the budget.
    For a fixed apex use the injection from quartets to five-sets through it.
    'forced' only checks the six fixed pairs and the four row bits. -/
theorem restrict_budget {ι κ : Type} (words : ι → Word)
    (inc : κ → ι) (inj : ∀ a b, inc a = inc b → a = b)
    (forced : κ → Prop) (sound : ∀ a, forced a → Mono (words (inc a)))
    (budget : AtMostOne (fun i => Mono (words i))) : AtMostOne forced := by
  intro a b ha hb
  exact inj a b (budget _ _ (sound a ha) (sound b hb))

/-- Pushing a possible sole defect into a discarded fibre.
    'move' maps an old five-set to its translated five-set.
    One needs a translation for EACH possible defect, and surjectivity
    to cover every non-discarded constraint in the translated instance. -/
theorem discard_fibre {ι G : Type} (words : G → ι → Word)
    (allowed : G → Prop) (discard : ι → Prop) (g : G) (hg : allowed g)
    (shift : ∀ i, ∃ h, allowed h ∧ ∃ move : ι → ι,
      (∀ j, ∃ k, move k = j) ∧ discard (move i) ∧
      ∀ k, (Mono (words h (move k)) ↔ Mono (words g k)))
    (budget : AtMostOne (fun i => Mono (words g i))) :
    ∃ h, allowed h ∧ ∀ j, ¬ discard j → TwoClauses (words h j) := by
  by_cases ex : ∃ i, Mono (words g i)
  · obtain ⟨i, hi⟩ := ex
    obtain ⟨h, hh, move, onto, drop, keep⟩ := shift i
    refine ⟨h, hh, ?_⟩
    intro j hj
    obtain ⟨k, rfl⟩ := onto j
    apply (sat_iff _).mpr
    intro hm
    have hk := (keep k).mp hm
    exact hj ((budget i k hi hk) ▸ drop)
  · exact ⟨g, hg, fun j _ => (sat_iff _).mpr (fun h => ex ⟨j,h⟩)⟩

/-- At order 43 the translation by -26 times the vertex sum suffices.
    The vertex sum changes by five times the translation offset. -/
theorem centre : ∀ s : Fin 43, (s.val + 5 * (17 * s.val % 43)) % 43 = 0 := by
  decide

/- Proof rule for the binary certificates. 'conflict' is the semantic
   contract of the unit propagator at a leaf. Its implementation and
   the serialized trees are outside this theorem. -/
inductive Tree (V : Type) where
  | leaf
  | split (v : V) (left right : Tree V)

variable {V : Type}
abbrev Region (V : Type) := (V → Bool) → Prop
def branch (p : Region V) (v : V) (b : Bool) : Region V :=
  fun x => p x ∧ x v = b

def Valid (conflict : Region V → Prop) : Tree V → Region V → Prop
  | .leaf, p => conflict p
  | .split v l r, p => Valid conflict l (branch p v false) ∧
                       Valid conflict r (branch p v true)

theorem refutation (goal : Region V) (conflict : Region V → Prop)
    (sound : ∀ p, conflict p → ∀ x, p x → ¬ goal x)
    (t : Tree V) (p : Region V) (ok : Valid conflict t p) :
    ∀ x, p x → ¬ goal x := by
  induction t generalizing p with
  | leaf => exact sound p ok
  | split v l r ihL ihR =>
    intro x hx
    change Valid conflict l (branch p v false) ∧ Valid conflict r (branch p v true) at ok
    cases h : x v with
    | false => exact ihL _ ok.1 x ⟨hx,h⟩
    | true => exact ihR _ ok.2 x ⟨hx,h⟩

#print axioms refutation
#print axioms sat_iff
#print axioms restrict_budget
#print axioms discard_fibre
#print axioms centre
end Ramsey
