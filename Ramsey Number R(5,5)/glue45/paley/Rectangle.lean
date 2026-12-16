/- Lean 4.8 core. A successful tree rules out every compatible total colouring.
   In a whole board a triangle in the common neighbourhood forbids a colour.
   In a board lying inside a red neighbourhood, a red edge suffices instead. -/
namespace Rectangle
variable {V : Type}
abbrev Partial (V : Type) := V → V → Bool → Prop
abbrev Total (V : Type) := V → V → Bool
def Edge (g : Total V) (c : Bool) (i j : V) : Prop :=
  i ≠ j ∧ g i j = c
def Extends (g : Total V) (p : Partial V) : Prop :=
  ∀ i j c, p i j c → Edge g c i j
def Legal (small : Bool) (g : Total V) : Prop :=
  (∀ i j x y, small = true → Edge g true i j →
    Edge g true i x → Edge g true i y →
    Edge g true j x → Edge g true j y → Edge g true x y → False) ∧
  (∀ c i j x y z, Edge g c i j →
    Edge g c i x → Edge g c i y → Edge g c i z →
    Edge g c j x → Edge g c j y → Edge g c j z →
    Edge g c x y → Edge g c x z → Edge g c y z → False)
inductive Blocked (p : Partial V) (small : Bool) (i j : V) : Bool → Prop where
  | four (h : small = true) (x y : V)
      (a : p i x true) (b : p i y true)
      (d : p j x true) (e : p j y true) (f : p x y true) : Blocked p small i j true
  | five (c : Bool) (x y z : V)
      (a : p i x c) (b : p i y c) (d : p i z c)
      (e : p j x c) (f : p j y c) (h : p j z c)
      (k : p x y c) (l : p x z c) (m : p y z c) : Blocked p small i j c

theorem blocked_sound {p : Partial V} {small c : Bool} {i j : V}
    (b : Blocked p small i j c) {g : Total V}
    (h : Extends g p) (ok : Legal small g) : ¬ Edge g c i j := by
  intro ij
  cases b with
  | four hs x y a b d e f =>
    exact ok.1 i j x y hs ij (h _ _ _ a) (h _ _ _ b) (h _ _ _ d)
      (h _ _ _ e) (h _ _ _ f)
  | five c x y z a b d e f h' k l m =>
    exact ok.2 c i j x y z ij (h _ _ _ a) (h _ _ _ b) (h _ _ _ d)
      (h _ _ _ e) (h _ _ _ f) (h _ _ _ h') (h _ _ _ k) (h _ _ _ l) (h _ _ _ m)

def Paint (p : Partial V) (i j : V) (c : Bool) : Partial V :=
  fun x y d => p x y d ∨ ((x = i ∧ y = j) ∨ (x = j ∧ y = i)) ∧ d = c
def Symmetric (g : Total V) := ∀ i j, g i j = g j i
theorem extend_paint {p : Partial V} {g : Total V} {i j : V}
    (h : Extends g p) (sym : Symmetric g) (ne : i ≠ j) :
    Extends g (Paint p i j (g i j)) := by
  intro x y c a
  rcases a with old | ⟨pair,rfl⟩
  · exact h x y c old
  · rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨ne,rfl⟩
    · exact ⟨Ne.symm ne,sym _ _⟩

inductive Reject (small : Bool) : Partial V → Prop where
  | direct {p : Partial V} (i j : V) (c : Bool)
      (known : p i j c) (bad : Blocked p small i j c) : Reject small p
  | clash {p : Partial V} (i j : V) (ne : i ≠ j)
      (b : Blocked p small i j false) (r : Blocked p small i j true) : Reject small p
  | force {p : Partial V} (i j : V) (ne : i ≠ j) (c : Bool)
      (b : Blocked p small i j c) (child : Reject small (Paint p i j (!c))) :
      Reject small p
  | split {p : Partial V} (i j : V) (ne : i ≠ j)
      (left : Reject small (Paint p i j false)) (right : Reject small (Paint p i j true)) :
      Reject small p

theorem sound {p : Partial V} {small : Bool} (proof : Reject small p)
    {g : Total V} (sym : Symmetric g) (ok : Legal small g) : ¬ Extends g p := by
  induction proof with
  | direct i j c known bad =>
    intro h
    exact blocked_sound bad h ok (h i j c known)
  | clash i j ne b r =>
    intro h
    cases eq : g i j with
    | false => exact blocked_sound b h ok ⟨ne,eq⟩
    | true => exact blocked_sound r h ok ⟨ne,eq⟩
  | force i j ne c b _ ih =>
    intro h
    have diff : g i j ≠ c := fun eq => blocked_sound b h ok ⟨ne,eq⟩
    have v := extend_paint h sym ne
    have eq : g i j = (!c) := by cases c <;> cases _e : g i j <;> simp_all
    rw [eq] at v
    exact ih v
  | split i j ne _ _ lh rh =>
    intro h
    have v := extend_paint h sym ne
    cases eq : g i j with
    | false => rw [eq] at v; exact lh v
    | true => rw [eq] at v; exact rh v
#print axioms blocked_sound
#print axioms sound
end Rectangle
