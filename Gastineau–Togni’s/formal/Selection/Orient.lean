import Selection.Base

/-!
Two matchings admit a common two-coloring. This gives the two-choice
case of the incidence argument for arrows without any finiteness
assumption or external graph library.
-/
namespace Selection

variable {V : Type}

/-- Choose one endpoint of an unordered pair in a consistent way. -/
noncomputable def pick (x y : V) : V :=
  Classical.choose (show ∃ t, t = x ∨ t = y from ⟨x,.inl rfl⟩)

theorem pick_cases (x y : V) : pick x y = x ∨ pick x y = y :=
  Classical.choose_spec (show ∃ t, t = x ∨ t = y from ⟨x,.inl rfl⟩)

theorem pick_symm (x y : V) : pick x y = pick y x := by
  have h : (fun t => t = x ∨ t = y) = (fun t => t = y ∨ t = x) :=
    funext fun _ => propext or_comm
  have aux : ∀ (P Q : V → Prop), P = Q → ∀ (hp : ∃ x, P x) (hq : ∃ x, Q x),
      Classical.choose hp = Classical.choose hq := by
    rintro P _ rfl hp hq
    rfl
  exact aux _ _ h ⟨x,.inl rfl⟩ ⟨y,.inl rfl⟩

theorem prefer (x y : V) (h : x ≠ y) : pick x y = x ↔ ¬pick y x = y := by
  rw [pick_symm]
  have hh := pick_cases y x
  grind

structure Swap (a : V → V) : Prop where
  twice : ∀ x, a (a x) = x
  free : ∀ x, a x ≠ x

theorem Swap.inj {a : V → V} (h : Swap a) : Function.Injective a :=
  fun x y he => (h.twice x).symm.trans ((congrArg a he).trans (h.twice y))

namespace Orientation

def orbit (f : V → V) (x y : V) := ∃ i j, walk f i x = walk f j y

theorem shift (f : V → V) (x : V) : orbit f (f x) = orbit f x := by
  apply funext
  intro y
  apply propext
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨i+1,j,(walk_succ _ _ _).trans h⟩
  · rintro ⟨i,j,h⟩
    exact ⟨i,j+1,(walk_succ _ _ _).symm.trans (congrArg f h)⟩

theorem no_cross {a b : V → V} (ha : Swap a) (hb : Swap b) (x : V) (k : Nat) :
    walk (a ∘ b) k x ≠ a x := by
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
   match k with
   | 0 => exact (ha.free x).symm
   | 1 =>
    intro h
    exact hb.free x (ha.inj h)
   | k+2 =>
    intro h
    have hb' := ha.inj (show a (b (walk (a ∘ b) (k+1) x)) = a x from h)
    have h' := congrArg b hb'
    rw [hb.twice,walk_succ] at h'
    apply ih k (by omega) ((a ∘ b) x)
    exact h'.trans (ha.twice _).symm

theorem orbits_differ {a b : V → V} (ha : Swap a) (hb : Swap b) (x : V) :
    orbit (a ∘ b) x ≠ orbit (a ∘ b) (a x) := by
  let f := a ∘ b
  have fi : Function.Injective f := fun _ _ h => hb.inj (ha.inj h)
  have cancel : ∀ k, Function.Injective (walk f k) := by
    intro k
    induction k with
    | zero => exact fun _ _ h => h
    | succ k ih => exact fun _ _ h => ih (fi h)
  intro he
  have h : orbit f x (a x) := by
    change orbit (a ∘ b) x (a x)
    rw [he]
    exact ⟨0,0,rfl⟩
  obtain ⟨i,j,hij⟩ := h
  rcases Nat.le_total i j with hle | hle
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm, walk_add] at hij
    exact no_cross ha hb (a x) k (((cancel i) hij).symm.trans (ha.twice _).symm)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm, walk_add] at hij
    exact no_cross ha hb x k ((cancel j) hij)

/-- Alternate the truth value along both involutions. -/
theorem alternating {a b : V → V} (ha : Swap a) (hb : Swap b) :
    ∃ P : V → Prop, (∀ x, P (a x) ↔ ¬ P x) ∧ (∀ x, P (b x) ↔ ¬ P x) := by
  let f := a ∘ b
  let S := orbit f
  refine ⟨fun x => pick (S x) (S (a x)) = S x, ?_, ?_⟩
  · intro x
    dsimp only
    rw [ha.twice]
    exact prefer _ _ (orbits_differ ha hb x).symm
  · intro x
    have h1 : S (a (b x)) = S x := shift f x
    have h2 : S (b x) = S (a x) := by
      have hh := shift f (b x)
      change S (a (b (b x))) = S (b x) at hh
      rw [hb.twice] at hh
      exact hh.symm
    dsimp only
    rw [h1,h2]
    exact prefer _ _ (orbits_differ ha hb x).symm

/-- A partial matching can be completed by doubling the vertex set
and matching exposed points with their copies. -/
theorem partial_alternating {a : V → V} (ha : Swap a) (R : V → V → Prop)
    (sym : ∀ {x y}, R x y → R y x)
    (funct : ∀ {x y z}, R x y → R x z → y = z)
    (free : ∀ x, ¬R x x) :
    ∃ P : V → Prop, (∀ x, P (a x) ↔ ¬ P x) ∧ (∀ x y, R x y → (P y ↔ ¬ P x)) := by
  classical
  let A : V × Bool → V × Bool := fun p => (a p.1, p.2)
  let B : V × Bool → V × Bool := fun p =>
    if h : ∃ q, R p.1 q then (Classical.choose h,p.2) else (p.1,!p.2)
  have hA : Swap A := by
    constructor
    · rintro ⟨x,t⟩
      simp [A,ha.twice]
    · rintro ⟨x,t⟩ he
      exact ha.free x (congrArg Prod.fst he)
  have hR : ∀ x y, R x y → ∀ t, B (x,t) = (y,t) := by
    intro x y h t
    have hh : ∃ q, R x q := ⟨y,h⟩
    simp only [B,dif_pos hh,funct (Classical.choose_spec hh) h]
  have hB : Swap B := by
    constructor
    · rintro ⟨x,t⟩
      by_cases h : ∃ q, R x q
      · obtain ⟨y,hy⟩ := h
        rw [hR x y hy, hR y x (sym hy)]
      · simp [B,h]
    · rintro ⟨x,t⟩ he
      by_cases h : ∃ q, R x q
      · obtain ⟨y,hy⟩ := h
        rw [hR x y hy] at he
        have hyx : y = x := congrArg Prod.fst he
        exact free x (hyx ▸ hy)
      · cases t <;> simp [B,h] at he
  obtain ⟨P,pa,pb⟩ := alternating hA hB
  refine ⟨fun x => P (x,false),fun x => pa (x,false),?_⟩
  intro x y h
  dsimp only
  rw [←hR x y h false]
  exact pb _

end Orientation
end Selection
