/- Standalone Lean 4 proof of the choice of a root in a regular
   K4-free graph. The sums use ordered triples, so no division is needed. -/
namespace Triangle
variable {V : Type}
def tot (s : List V) (f : V → Int) : Int :=
  match s with
  | [] => 0
  | x :: xs => f x + tot xs f

theorem rep (s : List V) (f g : V → Int) (h : ∀ x, f x = g x) :
    tot s f = tot s g := congrArg (tot s) (funext h)

theorem plus (s : List V) (f g : V → Int) :
    tot s (fun x => f x + g x) = tot s f + tot s g := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [tot, ih]; omega

theorem minus (s : List V) (f g : V → Int) :
    tot s (fun x => f x - g x) = tot s f - tot s g := by
  induction s with
  | nil => simp [tot]
  | cons x xs ih => simp only [tot, ih]; omega

theorem scale (s : List V) (c : Int) (f : V → Int) :
    tot s (fun x => c * f x) = c * tot s f := by
  induction s with
  | nil => simp [tot]
  | cons x xs ih => simp only [tot, ih, Int.mul_add]

theorem ones (s : List V) : tot s (fun _ => 1) = ↑s.length := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [tot,ih,List.length_cons]; omega

theorem swap (s t : List V) (f : V → V → Int) :
    tot s (fun i => tot t (f i)) = tot t (fun j => tot s (fun i => f i j)) := by
  induction s with
  | nil =>
    simp only [tot]
    induction t with
    | nil => rfl
    | cons x xs ih => simp only [tot]; omega
  | cons x xs ih => simp only [tot, ih, plus]

theorem some_ge (s : List V) (f g : V → Int) (h : s ≠ []) (eq : tot s f = tot s g) :
    ∃ x, x ∈ s ∧ f x ≥ g x := by
  apply Classical.byContradiction
  intro bad
  have small : ∀ x, x ∈ s → f x < g x := by
    intro x hx
    have h1 : ¬ f x ≥ g x := fun ge => bad ⟨x,hx,ge⟩
    omega
  have claim : ∀ t : List V, (∀ x, x ∈ t → f x < g x) →
      tot t f + (↑t.length : Int) ≤ tot t g := by
    intro t
    induction t with
    | nil => simp [tot]
    | cons x xs ih =>
      intro b
      have b1 := b x (by simp)
      have b2 := ih (fun y hy => b y (List.mem_cons_of_mem _ hy))
      simp only [tot,List.length_cons]
      omega
  have h2 := claim s small
  cases s with
  | nil => exact h rfl
  | cons x xs => simp only [List.length_cons] at h2; omega

structure Graph (s : List V) where
  a : V → V → Int
  sym : ∀ i j, a i j = a j i
  bit : ∀ i j, a i j = 0 ∨ a i j = 1
  regular : ∀ i, tot s (a i) = 10
  free : ∀ i j k x, a i j * a i k * a j k * a i x * a j x * a k x = 0

namespace Graph
variable {s : List V} (G : Graph s)
def joint (i j : V) := tot s fun k => G.a i k * G.a j k
def tri (i j k : V) := G.a i j * G.a i k * G.a j k
def missed (i j k x : V) := (1 - G.a i x) * (1 - G.a j x) * (1 - G.a k x)
def privateCount (x : V) := tot s fun i => tot s fun j => tot s fun k =>
  G.tri i j k * G.missed i j k x
def score (i : V) := tot s fun j => G.a i j *
  (3 * (G.joint i j * G.joint i j) + (↑s.length - 30) * G.joint i j)

theorem oneTrip (i j k : V) :
    (tot s fun x => G.tri i j k * G.missed i j k x) =
      G.tri i j k * (↑s.length - 30 + G.joint i j + G.joint i k + G.joint j k) := by
  have step (x : V) :
      G.tri i j k * G.missed i j k x =
      G.tri i j k * (1 - G.a i x - G.a j x - G.a k x +
        G.a i x * G.a j x + G.a i x * G.a k x + G.a j x * G.a k x) := by
    have z := G.free i j k x
    unfold tri missed
    rcases G.bit i x with a|a <;> rcases G.bit j x with b|b <;>
      rcases G.bit k x with c|c <;> simp [a,b,c] at z ⊢ <;> omega
  rw [rep _ _ _ step, scale]
  congr 1
  simp only [plus,minus,ones,G.regular,joint]
  omega

def triple (t : List V) (f : V → V → V → Int) :=
  tot t fun i => tot t fun j => tot t (f i j)

theorem split (t : List V) (f g : V → V → V → Int) :
    triple t (fun i j k => f i j k + g i j k) = triple t f + triple t g := by
  simp only [triple,plus]

theorem flip (t : List V) (f : V → V → V → Int) :
    triple t f = triple t (fun i j k => f i k j) := by
  apply rep
  intro i
  exact swap t t (f i)

theorem firstSwap (t : List V) (f : V → V → V → Int) :
    triple t f = triple t (fun i j k => f j i k) :=
  swap t t fun i j => tot t (f i j)

theorem collect (w : V → V → Int) :
    triple s (fun i j k => G.tri i j k * w i j) =
      tot s (fun i => tot s fun j => G.a i j * (w i j * G.joint i j)) := by
  apply rep
  intro i
  apply rep
  intro j
  rw [← Int.mul_assoc, joint, ← scale]
  apply rep
  intro k
  simp only [tri,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem rotate : triple s (fun i j k => G.tri i j k * G.joint i k) =
    triple s (fun i j k => G.tri i j k * G.joint i j) := by
  rw [flip]
  apply congrArg (triple s)
  funext i j k
  simp only [tri,G.sym k j,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem rotate' : triple s (fun i j k => G.tri i j k * G.joint j k) =
    triple s (fun i j k => G.tri i j k * G.joint i j) := by
  rw [← G.rotate,firstSwap]
  apply congrArg (triple s)
  funext i j k
  simp only [tri,G.sym j i,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem balance : tot s G.privateCount = tot s G.score := by
  have h : tot s G.privateCount =
      triple s (fun i j k => tot s fun x => G.tri i j k * G.missed i j k x) := by
    unfold privateCount triple
    rw [swap]
    apply rep
    intro i
    rw [swap]
    apply rep
    intro j
    rw [swap]
  rw [h]
  have ht : (fun i j k => tot s fun x => G.tri i j k * G.missed i j k x) =
      (fun i j k => G.tri i j k * (↑s.length - 30) + G.tri i j k * G.joint i j +
       G.tri i j k * G.joint i k + G.tri i j k * G.joint j k) := by
    funext i j k
    rw [G.oneTrip]
    simp only [Int.mul_add]
  rw [ht,split,split,split,G.rotate,G.rotate',G.collect (fun _ _ => ↑s.length - 30),G.collect G.joint]
  simp only [← plus]
  apply rep
  intro i
  apply rep
  intro j
  simp only [Int.mul_add,Int.mul_left_comm (G.a i j) 3]
  omega

/-- The private graph at the chosen root has enough ordered triangles. -/
theorem select (nonempty : s ≠ []) : ∃ x, x ∈ s ∧ G.privateCount x ≥ G.score x :=
  some_ge s _ _ nonempty G.balance

#print axioms select
end Graph
end Triangle
