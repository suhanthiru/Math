/- The positive theorem, conditional only on terminal values, the 100-bit
   range and the verified edge bounds of a table. Undirected cuts are modeled
   by Boolean functions on a finite list of vertices. Edge capacities here
   are natural numbers. This proof does not read the external table. -/
import Edges

namespace CutModel
open Interval

variable {V T : Type}

abbrev Shore (V : Type) := V → Bool
abbrev Graph (V : Type) := List (V × V × Nat)

def cost : Graph V → Shore V → Nat
  | [], _ => 0
  | (x,y,c) :: g, s => (if s x = s y then 0 else c) + cost g s

def meet (s t : Shore V) : Shore V := fun v => s v && t v
def join (s t : Shore V) : Shore V := fun v => s v || t v
def diff (s t : Shore V) : Shore V := fun v => s v && !(t v)

theorem uncross (g : Graph V) (s t : Shore V) :
    cost g (meet s t) + cost g (join s t) ≤ cost g s + cost g t ∧
    cost g (diff s t) + cost g (diff t s) ≤ cost g s + cost g t := by
  induction g with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons e g ih =>
    obtain ⟨x,y,c⟩ := e
    simp only [cost]
    have localBound (a b d e : Bool) :
        (if (a && d) = (b && e) then 0 else c) +
        (if (a || d) = (b || e) then 0 else c) ≤
        (if a = b then 0 else c) + (if d = e then 0 else c) ∧
        (if (a && !d) = (b && !e) then 0 else c) +
        (if (d && !a) = (e && !b) then 0 else c) ≤
        (if a = b then 0 else c) + (if d = e then 0 else c) := by
      cases a <;> cases b <;> cases d <;> cases e <;> simp <;> omega
    have h := localBound (s x) (s y) (t x) (t y)
    have mix {a b d e a' b' d' e' : Nat} (h₀ : a + b ≤ d + e)
        (h₁ : a' + b' ≤ d' + e') :
        a + a' + (b + b') ≤ d + d' + (e + e') := by omega
    exact ⟨mix h.1 ih.1, mix h.2 ih.2⟩

def pins (τ : T → V) (r : Shore T) (s : Shore V) :=
  ∀ t, s (τ t) = r t

/-- Graph entropies are attained minima with the prescribed terminal sides. -/
structure Entropy (g : Graph V) (τ : T → V) (S : Shore T → Nat) : Prop where
  lower : ∀ r s, pins τ r s → S r ≤ cost g s
  attained : ∀ r, ∃ s, pins τ r s ∧ cost g s = S r

variable {g : Graph V} {τ : T → V} {S : Shore T → Nat}

def optimal (g : Graph V) (τ : T → V) (S : Shore T → Nat)
    (r : Shore T) (s : Shore V) := pins τ r s ∧ cost g s = S r

def least (g : Graph V) (τ : T → V) (S : Shore T → Nat)
    (r : Shore T) (s : Shore V) :=
  optimal g τ S r s ∧ ∀ u, optimal g τ S r u → ∀ v, s v = true → u v = true

theorem Entropy.meetOptimal (hc : Entropy g τ S) {a b : Shore T} {s t : Shore V}
    (hs : optimal g τ S a s) (ht : optimal g τ S b t)
    (incl : ∀ i, a i = true → b i = true) : optimal g τ S a (meet s t) := by
  have first : pins τ a (meet s t) := by
    intro i
    simp only [meet, hs.1 i, ht.1 i]
    cases e : a i with
    | false => rfl
    | true => simp [incl i e]
  have other : pins τ b (join s t) := by
    intro i
    simp only [join,hs.1 i,ht.1 i]
    cases e : a i with
    | false => simp
    | true => simp [incl i e]
  have one := hc.lower _ _ first
  have two := hc.lower _ _ other
  have h := (uncross g s t).1
  rw [hs.2,ht.2] at h
  exact ⟨first,by omega⟩

theorem Entropy.diffOptimal (hc : Entropy g τ S) {a b : Shore T} {s t : Shore V}
    (hs : optimal g τ S a s) (ht : optimal g τ S b t)
    (disj : ∀ i, a i = true → b i = false) : optimal g τ S a (diff s t) := by
  have first : pins τ a (diff s t) := by
    intro i
    simp only [diff,hs.1 i,ht.1 i]
    cases e : a i with
    | false => rfl
    | true => simp [disj i e]
  have other : pins τ b (diff t s) := by
    intro i
    simp only [diff,hs.1 i,ht.1 i]
    cases e : a i with
    | false => simp
    | true => simp [disj i e]
  have one := hc.lower _ _ first
  have two := hc.lower _ _ other
  have h := (uncross g s t).2
  rw [hs.2,ht.2] at h
  exact ⟨first,by omega⟩

/-- Intersect optimum shores, choosing one witness per vertex if the
    vertex can be excluded by an optimum. -/
theorem Entropy.leastExists (hc : Entropy g τ S)
    (vs : List V) (all : ∀ v, v ∈ vs) (r : Shore T) :
    ∃ s, least g τ S r s := by
  have aux (xs : List V) : ∃ s, optimal g τ S r s ∧
      ∀ v ∈ xs, ∀ u, optimal g τ S r u → s v = true → u v = true := by
    induction xs with
    | nil =>
      obtain ⟨s,h⟩ := hc.attained r
      exact ⟨s,h,by simp⟩
    | cons a l ih =>
      obtain ⟨s,h,h'⟩ := ih
      by_cases b : ∃ u, optimal g τ S r u ∧ u a = false
      · obtain ⟨u,hu,ea⟩ := b
        refine ⟨meet s u, hc.meetOptimal h hu (fun _ h => h), ?_⟩
        intro v hv t ht he
        obtain ⟨e,f⟩ := Bool.and_eq_true _ _ |>.mp he
        rcases List.mem_cons.mp hv with rfl | hv
        · simp [ea] at f
        · exact h' v hv t ht e
      · refine ⟨s,h,?_⟩
        intro v hv t ht he
        rcases List.mem_cons.mp hv with rfl | hv
        · cases e : t v with
          | false => exact False.elim (b ⟨t,ht,e⟩)
          | true => rfl
        · exact h' v hv t ht he
  obtain ⟨s,h,h'⟩ := aux vs
  exact ⟨s,h,fun u hu v => h' v (all v) u hu⟩

/-- At each vertex the two chosen sides of any two terminal splits meet. -/
theorem Entropy.realizesPair (hc : Entropy g τ S)
    {a b : Shore T} {s t : Shore V}
    (hs : least g τ S a s) (ht : least g τ S b t) (v : V)
    (o : T) (ha : a o = false) (hb : b o = false) :
    ∃ i, s v = a i ∧ t v = b i := by
  cases es : s v <;> cases et : t v
  · exact ⟨o,ha.symm,hb.symm⟩
  · by_cases good : ∃ i, false = a i ∧ true = b i
    · exact good
    have h : ∀ i, b i = true → a i = true := by
      intro i e
      cases f : a i with
      | false => exact False.elim (good ⟨i,f.symm,e.symm⟩)
      | true => rfl
    have h' := ht.2 _ (hc.meetOptimal ht.1 hs.1 h) v et
    simp [meet,es] at h'
  · by_cases good : ∃ i, true = a i ∧ false = b i
    · exact good
    have h : ∀ i, a i = true → b i = true := by
      intro i e
      cases f : b i with
      | false => exact False.elim (good ⟨i,e.symm,f.symm⟩)
      | true => rfl
    have h' := hs.2 _ (hc.meetOptimal hs.1 ht.1 h) v es
    simp [meet,et] at h'
  · by_cases good : ∃ i, true = a i ∧ true = b i
    · exact good
    have h : ∀ i, a i = true → b i = false := by
      intro i e
      cases f : b i with
      | false => rfl
      | true => exact False.elim (good ⟨i,e.symm,f.symm⟩)
    have h' := hs.2 _ (hc.diffOptimal hs.1 ht.1 h) v es
    simp [diff,et] at h'
end CutModel

namespace CutModel
open Interval
variable {V T : Type} {n m : Nat}

/-- Total cost obtained by summing the weighted distances at edges. -/
def total : Graph V → (V → Word n) → Nat
  | [], _ => 0
  | (x,y,c) :: g, a => c * dist (a x) (a y) + total g a

theorem contractTotal (g : Graph V) (a : V → Word n) (b : V → Word m)
    (h : ∀ x y, dist (b x) (b y) ≤ 2 * dist (a x) (a y)) :
    total g b ≤ 2 * total g a := by
  induction g with
  | nil => exact Nat.le_refl _
  | cons e g ih =>
    obtain ⟨x,y,c⟩ := e
    have u := Nat.mul_le_mul_left c (h x y)
    rw [Nat.mul_left_comm c 2] at u
    simp only [total, Nat.mul_add 2]
    exact Nat.add_le_add u ih

theorem addMass (a b : Word n) :
    mass (fun i => a i + b i) = mass a + mass b := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change a 0 + b 0 + mass (n := k) (fun i => a i.succ + b i.succ) =
      a 0 + mass (n := k) (fun i => a i.succ) + (b 0 + mass (n := k) (fun i => b i.succ))
    rw [ih (fun i => a i.succ) (fun i => b i.succ)]
    omega

theorem scaleMass (k : Nat) (a : Word n) :
    mass (fun i => k * a i) = k * mass a := by
  induction n with
  | zero => simp [mass]
  | succ m ih =>
    change k * a 0 + mass (n := m) (fun i => k * a i.succ) =
      k * (a 0 + mass (n := m) (fun i => a i.succ))
    rw [ih (fun i => a i.succ), Nat.mul_add]

theorem leMass (a b : Word n) (h : ∀ i, a i ≤ b i) : mass a ≤ mass b := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.add_le_add (h 0) (ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => h i.succ))

def put (w : Nat) (b : Bool) := if b then w else 0

theorem put_gap (i j : Bool) (w c : Nat) :
    w * (if i = j then 0 else c) = c * gap (put w i) (put w j) := by
  cases i <;> cases j <;> simp [put, gap, Nat.mul_comm]

/-- Counting the same edge-coordinate incidences by columns instead. -/
theorem changeOrder (g : Graph V) (w : Word n) (s : Fin n → Shore V) :
    total g (fun v i => put (w i) (s i v)) =
      mass (fun i => w i * cost g (s i)) := by
  induction g with
  | nil =>
    have h : mass (fun _ : Fin n => 0) = 0 := by
      rw [← from_zero,Compatible.self]
    simp [cost,total,h]
  | cons e g ih =>
    obtain ⟨x,y,c⟩ := e
    simp only [total, ih, cost, Nat.mul_add, put_gap]
    rw [addMass (fun i => c * gap (put (w i) (s i x)) (put (w i) (s i y)))
      (fun i => w i * cost g (s i)), scaleMass]
    rfl

def halfIndex {n : Nat} (i : Fin (2*n)) : Fin n := ⟨i.val / 2, by omega⟩

theorem countTwice (a : Word n) :
    mass (n := 2*n) (fun i => a (halfIndex i)) = 2 * mass a := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h (i : Fin (2*k)) : halfIndex (n := k+1) i.succ.succ = (halfIndex i).succ := by
      apply Fin.ext
      simp only [halfIndex,Fin.val_succ]
      omega
    have h0 : halfIndex (n := k+1) (0 : Fin (2*k+2)) = 0 := by
      apply Fin.ext; simp [halfIndex]
    have h1 : halfIndex (n := k+1) (0 : Fin (2*k+1)).succ = 0 := by
      apply Fin.ext; simp [halfIndex]
    change a (halfIndex (n := k+1) 0) + (a (halfIndex (n := k+1) (0 : Fin (2*k+1)).succ) + mass (n := 2*k) (fun i => a (halfIndex (n := k+1) i.succ.succ))) =
      2 * (a 0 + mass (n := k) (fun i => a i.succ))
    simp only [h0,h1,h]
    have j := ih (fun i => a i.succ)
    change mass (n := 2*k) (fun i => a (halfIndex i).succ) = _ at j
    omega
end CutModel

namespace T8
open Interval CutModel

def leftTerm (i : Fin 27) : Shore Terminal :=
  fun t => decide (t.val ∈ (left[i.val]!).1)
def width (i : Fin 27) : Nat := (left[i.val]!).2
def rightTerm (i : Fin 50) : Shore Terminal :=
  fun t => decide (t.val ∈ right[i.val]!)

def doubledPin (t : Terminal) : Word 100 :=
  fun i => q t (halfIndex (n := 50) i)

/-- This structure specifies precisely the three table obligations after
    bringing the 14 primitive A slots to the front on the right. -/
structure DoubledTable (f : domain → Word 100) : Prop where
  pins : ∀ t, f (terminal t) = doubledPin t
  binary : ∀ x i, f x i ≤ 1
  edges : ∀ x y : domain, Compatible.edge x.val y.val →
    dist (f x) (f y) ≤ 2 * dist x.val y.val

theorem p_eq (i : Fin 27) (t : Terminal) :
    p t i = put (width i) (leftTerm i t) := by
  simp [p,width,put,leftTerm]

theorem q_eq (i : Fin 50) (t : Terminal) :
    q t i = put 1 (rightTerm i t) := by
  simp [q,put,rightTerm]

def lhs (S : Shore Terminal → Nat) := mass fun i => width i * S (leftTerm i)
def rhs (S : Shore Terminal → Nat) := mass fun j => S (rightTerm j)

/-- From edge and pin tests on the doubled table to the primitive inequality
    on every finite nonnegative integer-capacity graph. -/
theorem graph_validity {V : Type} (vs : List V) (all : ∀ v, v ∈ vs)
    (g : Graph V) (τ : Terminal → V) (S : Shore Terminal → Nat)
    (hc : Entropy g τ S) (f : domain → Word 100) (hf : DoubledTable f) :
    rhs S ≤ lhs S := by
  have hs (i : Fin 27) := hc.leastExists vs all (leftTerm i)
  let s : Fin 27 → Shore V := fun i => Classical.choose (hs i)
  have hmin (i : Fin 27) : CutModel.least g τ S (leftTerm i) (s i) :=
    Classical.choose_spec (hs i)
  have h0 : ∀ i, leftTerm i 8 = false := by decide
  let u : V → Input := fun v i => put (width i) (s i v)
  have hu (v : V) : legal (u v) := by
    intro i j
    obtain ⟨t,hi,hj⟩ := hc.realizesPair (hmin i) (hmin j) v 8 (h0 i) (h0 j)
    exact ⟨t,by simp [u,hi,p_eq],by simp [u,hj,p_eq]⟩
  let X : V → domain := fun v => ⟨u v,hu v⟩
  have hX (t : Terminal) : X (τ t) = terminal t := by
    apply Subtype.ext
    change u (τ t) = p t
    funext i
    simp [u,(hmin i).1.1 t,p_eq]
  have leftCost : total g u = lhs S := by
    rw [show u = (fun v i => put (width i) (s i v)) from rfl, changeOrder]
    exact congrArg mass (funext fun i => congrArg (width i * ·) (hmin i).1.2)
  let b : V → Word 100 := fun v => f (X v)
  have bound : total g b ≤ 2 * total g u :=
    contractTotal g u b (fun v w => doubled_edges_suffice f hf.edges (X v) (X w))
  let y : Fin 100 → Shore V := fun i v => decide (b v i = 1)
  have bits : b = (fun v i => put 1 (y i v)) := by
    funext v i
    have h : b v i ≤ 1 := hf.binary (X v) i
    simp only [y,put,decide_eq_true_eq]
    split <;> omega
  have hy (i : Fin 100) : pins τ (rightTerm (halfIndex (n := 50) i)) (y i) := by
    intro t
    simp only [y,b,hX,hf.pins,doubledPin,q_eq,put]
    cases rightTerm (halfIndex (n := 50) i) t <;> decide
  have rightCost : 2 * rhs S ≤ total g b := by
    unfold rhs
    rw [← countTwice, bits, changeOrder g (fun _ : Fin 100 => 1) y]
    apply leMass
    intro i
    simp only [Nat.one_mul]
    exact hc.lower _ _ (hy i)
  rw [leftCost] at bound
  omega

#print axioms graph_validity
end T8
