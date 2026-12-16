/- Lean 4.8, core only. Theorems about the EFX inequalities. A utility
   domain needs ordered addition with cancellation (e.g. nonnegative reals).
   A bundle is a list of physical goods. The caller handles disjointness.
   The inequality is total(j) ≤ total(i) + v_i(g), including zero goods. -/
namespace EFX

class Values (U : Type) extends Add U, LE U, OfNat U 0 where
  refl : ∀ a : U, a ≤ a
  assoc : ∀ a b c : U, (a + b) + c = a + (b + c)
  comm : ∀ a b : U, a + b = b + a
  addZero : ∀ a : U, a + 0 = a
  mono : ∀ {a b x y : U}, a ≤ b → x ≤ y → a + x ≤ b + y
  cancel : ∀ a b c : U, (a + b ≤ a + c) ↔ b ≤ c
  trans : ∀ {a b c : U}, a ≤ b → b ≤ c → a ≤ c

variable {I G U : Type} [Values U]
open Values

def total (v : G → U) : List G → U
  | [] => 0
  | g :: rest => v g + total v rest

theorem join (v : G → U) (a b : List G) :
    total v (a ++ b) = total v a + total v b := by
  induction a with
  | nil => simp only [List.nil_append, total, comm (0 : U), addZero]
  | cons g rest ih =>
    change v g + total v (rest ++ b) = (v g + total v rest) + total v b
    rw [ih, assoc]

theorem mem_join {g : G} {a b : List G} : g ∈ a ++ b ↔ g ∈ a ∨ g ∈ b := by
  induction a with
  | nil => simp
  | cons h rest ih =>
    change g ∈ h :: (rest ++ b) ↔ g ∈ h :: rest ∨ g ∈ b
    rw [List.mem_cons, ih, List.mem_cons, or_assoc]

def Fair (v : I → G → U) (B : I → List G) : Prop :=
  ∀ i j g, g ∈ B j → total (v i) (B j) ≤ total (v i) (B i) + v i g

theorem favorites (v : I → G → U) (B : I → List G) (f : I → G)
    (pos : ∀ i g, 0 ≤ v i g) (best : ∀ i g, v i g ≤ v i (f i))
    (prior : Fair v B) : Fair v (fun i => f i :: B i) := by
  intro i j g hg
  change v i (f j) + total (v i) (B j) ≤ (v i (f i) + total (v i) (B i)) + v i g
  have casesG : g = f j ∨ g ∈ B j := List.mem_cons.mp hg
  cases casesG with
  | inr old =>
    rw [assoc]
    exact mono (best i (f j)) (prior i j g old)
  | inl eq =>
    subst g
    rw [comm (v i (f i) + total (v i) (B i)), cancel]
    cases e : B j with
    | nil =>
      change 0 ≤ v i (f i) + total (v i) (B i)
      have nonneg : ∀ l, 0 ≤ total (v i) l := by
        intro l
        induction l with
        | nil => exact Values.refl 0
        | cons a l ih =>
          have h := mono (pos i a) ih
          rw [addZero] at h
          exact h
      exact nonneg (f i :: B i)
    | cons h rest =>
      have mem : h ∈ B j := by rw [e]; exact List.mem_cons.mpr (.inl rfl)
      have t := prior i j h mem
      rw [e, comm (total (v i) (B i))] at t
      exact trans t (mono (best i h) (Values.refl _))

theorem commonBlock (v : I → G → U) (B : I → List G) (C : I → List G)
    (equal : ∀ i j, total (v i) (C j) = total (v i) (C i)) :
    Fair v (fun j => C j ++ B j) ↔
    Fair v B ∧ ∀ i j g, g ∈ C j →
       total (v i) (B j) ≤ total (v i) (B i) + v i g := by
  have reduce : ∀ i j g,
      (total (v i) (C j ++ B j) ≤ total (v i) (C i ++ B i) + v i g) ↔
      total (v i) (B j) ≤ total (v i) (B i) + v i g := by
    intro i j g
    rw [join, join, equal i j, assoc, cancel]
  constructor
  · intro h
    constructor
    · intro i j g hg
      exact (reduce i j g).mp (h i j g (mem_join.mpr (.inr hg)))
    · intro i j g hg
      exact (reduce i j g).mp (h i j g (mem_join.mpr (.inl hg)))
  · intro h i j g hg
    apply (reduce i j g).mpr
    cases mem_join.mp hg with
    | inl p => exact h.2 i j g p
    | inr p => exact h.1 i j g p

#print axioms favorites
#print axioms commonBlock
end EFX
