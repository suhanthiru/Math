/- A fixed edge with all remaining sites listed once.
   Scale all rational data to integers and shift BOTH projections by
   the same constant, so that they become natural numbers.
   A signed expression is represented by its two nonnegative parts.
   No Mathlib, axioms or native_decide. -/
import Init
namespace KissingEdge
variable {α : Type}

def total (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs

def row (f g : α → Nat) (x : α) : List α → Nat
  | [] => 0
  | y :: ys => f x * g y + g x * f y + row f g x ys

/-- A diagonal term uses one site. An off-diagonal term uses two. -/
def expand (f g : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x * g x + row f g x xs + expand f g xs

theorem row_eq (f g : α → Nat) (x : α) (xs : List α) :
    row f g x xs = f x * total g xs + g x * total f xs := by
  induction xs with
  | nil => simp [row, total, Nat.mul_zero]
  | cons y ys ih =>
    simp only [row, total, ih, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem expand_eq (f g : α → Nat) (xs : List α) :
    expand f g xs = total f xs * total g xs := by
  induction xs with
  | nil => simp [expand, total, Nat.mul_zero]
  | cons x xs ih =>
    simp only [expand, total, row_eq, ih, Nat.mul_add, Nat.add_mul, Nat.mul_comm,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem square_nonneg (a b : Nat) : a*b + b*a ≤ a*a + b*b := by
  cases Nat.le_total a b with
  | inl h =>
    let k := b-a
    have hk : a+k=b := Nat.add_sub_of_le h
    rw [← hk]
    apply Nat.le.intro (k := k*k)
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  | inr h =>
    let k := a-b
    have hk : b+k=a := Nat.add_sub_of_le h
    rw [← hk]
    apply Nat.le.intro (k := k*k)
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- h is a common nonnegative edge weight. f and g are the two legs. -/
theorem edge_nonneg (h : Nat) (f g : α → Nat) (xs : List α) :
    h * (expand f g xs + expand g f xs) ≤ h * (expand f f xs + expand g g xs) := by
  simp only [expand_eq]
  exact Nat.mul_le_mul_left h (square_nonneg _ _)

theorem all_edges {β : Type} (edges : List β) (sites : β → List α)
    (h : β → Nat) (f g : β → α → Nat) :
    total (fun e => h e * (expand (f e) (g e) (sites e) + expand (g e) (f e) (sites e))) edges ≤
    total (fun e => h e * (expand (f e) (f e) (sites e) + expand (g e) (g e) (sites e))) edges := by
  induction edges with
  | nil => exact Nat.zero_le _
  | cons e es ih => exact Nat.add_le_add (edge_nonneg _ _ _ _) ih

#print axioms all_edges
end KissingEdge
