/- Standalone Lean 4 core. Algebra of the large side, the convex row
   inequality, and soundness of an integer separating functional. -/
namespace Demand

/-- T,O are the low-colour sign counts and k,n the sizes of the two
    sign classes. The sum on the high side is computed in its own colour. -/
theorem highSide (T O k n s d : Int)
    (h : d = T - O) (balance : 2*d = k - n - s) :
    (n-O) - (k-1-T) = 1-d-s := by omega

/-- The four high-side price inequalities used in the replay. -/
theorem price14 (G base phi lo hi v x : Int)
    (mass : G + phi ≤ base) (split : phi = lo+hi) (cap : lo ≤ x)
    (p : v+2*hi+11 ≤ G) (q : 2*v+hi+14 ≤ G) :
    3*phi ≤ base+2*x-11-v ∧ 2*phi ≤ base+x-14-2*v := by omega

theorem price12 (G base phi lo hi v x : Int)
    (mass : G + phi ≤ base) (split : phi = lo+hi) (cap : lo ≤ x)
    (p : v+7 ≤ G) (q : v+hi+4 ≤ G) :
    phi ≤ base-7-v ∧ 2*phi ≤ base+x-4-v := by omega

def total (l : List Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => x + total xs

def loss (j : Int) (l : List Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => max 0 (j-x) + loss j xs

/-- A vertex lists the heights of its neighbours with repetitions equal
    to the excess on each edge. The empty list is permitted. -/
theorem convex (j : Int) (l : List Int) :
    max 0 (j * (l.length : Int) - total l) ≤ loss j l := by
  induction l with
  | nil => simp [total,loss]; omega
  | cons x xs ih =>
    have step : (↑xs.length.succ : Int) = ↑xs.length + 1 := by omega
    simp only [total,loss,List.length_cons,step,Int.mul_add,Int.mul_one]
    omega

def charges (j : Int) (rows : List (List Int)) : Int :=
  match rows with
  | [] => 0
  | l :: ls => max 0 (j * (l.length : Int) - total l) + charges j ls

theorem addLoss (j : Int) (x y : List Int) :
    loss j (x ++ y) = loss j x + loss j y := by
  induction x with
  | nil => simp [loss]
  | cons a xs ih =>
    change max 0 (j-a) + loss j (xs ++ y) = (max 0 (j-a) + loss j xs) + loss j y
    omega

theorem demand (j : Int) (rows : List (List Int)) :
    charges j rows ≤ loss j rows.join := by
  induction rows with
  | nil => simp [charges,loss,List.join]
  | cons a tail ih =>
    have convexRow := convex j a
    simp only [charges,List.join,addLoss]
    omega

theorem block (l : List Int) (b : Int) (cap : ∀ x ∈ l, x ≤ b) :
    total l ≤ (l.length : Int)*b := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have top : a ≤ b := cap a (by simp)
    have lo := ih (fun x hx => cap x (by simp [hx]))
    have step : (↑l.length.succ : Int) = ↑l.length + 1 := by omega
    simp only [total,List.length_cons,step,Int.add_mul,Int.one_mul]
    omega

/-- All five lists carry the evaluated scores with one entry per vertex
    or unit of weight. A strict dual margin rules out a witness. -/
theorem exclude (l₀ l₁ l₂ l₃ l₄ : List Int) (b₀ b₁ b₂ b₃ b₄ rhs : Int)
    (e₀ : ∀ x ∈ l₀, x ≤ b₀) (e₁ : ∀ x ∈ l₁, x ≤ b₁)
    (e₂ : ∀ x ∈ l₂, x ≤ b₂) (e₃ : ∀ x ∈ l₃, x ≤ b₃)
    (e₄ : ∀ x ∈ l₄, x ≤ b₄)
    (aggregate : rhs ≤ total l₀+total l₁+total l₂+total l₃+total l₄)
    (gap : (l₀.length : Int)*b₀+(l₁.length : Int)*b₁+
      (l₂.length : Int)*b₂+(l₃.length : Int)*b₃+(l₄.length : Int)*b₄ < rhs) :
    False := by
  have h₀ := block l₀ b₀ e₀
  have h₁ := block l₁ b₁ e₁
  have h₂ := block l₂ b₂ e₂
  have h₃ := block l₃ b₃ e₃
  have h₄ := block l₄ b₄ e₄
  omega
#print axioms highSide
#print axioms price14
#print axioms price12
#print axioms demand
#print axioms exclude
end Demand
