/- A specific lexicographic maximum which leaves a good unassigned.
   The input is the positive integer profile on the example page.
   Only physical masks are used. No parser, file or SAT solver is involved.
   Run from the main proof folder after build_lean.py with LEAN_PATH=local/build.
-/
import Packing

open Ten.Semantics Ten.Exchange Ten.Rename
namespace Ten.Example

def piece (x g w : Nat) := if hit x (2^g) then w else 0

def total (a b c d e f g h i j x : Nat) :=
  piece x 0 a + piece x 1 b + piece x 2 c + piece x 3 d + piece x 4 e +
  piece x 5 f + piece x 6 g + piece x 7 h + piece x 8 i + piece x 9 j

-- The rows are indexed by s, a, b, p in that order. These are the
-- actual utilities after multiplying each entry by 1024 and adding 2^g.
def val : Nat → Nat → Nat
  | 0 => total 14337 5122 4100 1032 1040 1056 1088 6272 1280 12800
  | 1 => total 1025 19458 19460 19464 34832 2080 9280 24704 33024 25088
  | 2 => total 23553 6146 9220 4104 20496 2080 4160 8320 1280 1536
  | 3 => total 1025 1026 1028 1032 2064 2080 7232 5248 3328 1536
  | _ => fun _ => 0

theorem piece_le {x y : Nat} (h : Under x y) (g w : Nat) :
    piece x g w ≤ piece y g w := by
  unfold piece
  rw [bit_hit,bit_hit]
  cases e : x.testBit g with
  | false => exact Nat.zero_le _
  | true => simp [h g e]

theorem mono {x y : Nat} (h : Under x y) (r : Nat) : val r x ≤ val r y := by
  have step : ∀ a b c d e f g i j k, total a b c d e f g i j k x ≤ total a b c d e f g i j k y := by
    intro a b c d e f g i j k
    unfold total
    repeat' first | apply Nat.add_le_add | exact piece_le h _ _
  match r with
  | 0 | 1 | 2 | 3 => apply step
  | _+4 => exact Nat.le_refl _

/-- Check all submasks of m on the n low bits. -/
def each : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, f => f 0
  | n+1, m, f => each n m f &&
      (!hit m (2^n) || each n m (fun x => f (2^n + x)))

theorem each_valid {n m x : Nat} {f : Nat → Bool}
    (bound : x < 1024) (lo : x < 2^n) (sub : Under x m)
    (h : each n m f = true) : f x = true := by
  induction n generalizing x f with
  | zero =>
    have e : x = 0 := by simp at lo; omega
    subst x
    exact h
  | succ n ih =>
    rw [each] at h
    obtain ⟨left,right⟩ := both h
    by_cases cut : x < 2^n
    · exact ih bound cut sub left
    rw [Nat.pow_succ] at lo
    let t := x-2^n
    have ht : t < 2^n := by dsimp [t]; omega
    have lt : t < 1024 := by dsimp [t]; omega
    have sum : 2^n + t = x := by dsimp [t]; omega
    have ap : Apart (2^n) t := by
      intro k e bit
      have : k = n := by simpa [powbit] using e
      subst k
      rw [Nat.testBit_lt_two_pow ht] at bit
      contradiction
    have eq : 2^n ||| t = x := (or_sum (by omega) lt ap).trans sum
    have small := right_under (2^n) t
    have big := left_under (2^n) t
    rw [eq] at small big
    have bit := (bit_under m n).mp (big.trans sub)
    rw [bit_hit,bit] at right
    have b := ih (f:=fun y => f (2^n + y)) lt ht (small.trans sub)
      ((eitherB right).resolve_left (by decide))
    change f (2^n + t) = true at b
    rwa [sum] at b

def room (occupied : Nat) := 1023 ^^^ occupied

theorem remains {x m : Nat} (h : x < 1024) (a : Apart x m) : Under x (room m) := by
  intro k e
  have u := all_under h k e
  have d : m.testBit k = false := by
    cases t : m.testBit k
    · rfl
    · exact False.elim (a k e t)
  simp [room,Nat.testBit_xor,u,d]

theorem disjBoth {x y z : Nat} (a : Apart x y) (b : Apart x z) : Apart x (y ||| z) := by
  intro k hx hy
  rw [Nat.testBit_or] at hy
  exact (eitherB hy).elim (a k hx) (b k hx)

/-- All tests of observer i comparing own against the target t. -/
def covers (i own t : Nat) : Bool :=
  (items t).all fun g => decide (val i (t-g) ≤ val i own)

def fair (y : Allocation) : Bool :=
  N.all fun i => N.all fun j => covers i (y i) (y j)

theorem floor {y : Allocation} (hy : fair y = true) {i j q : Nat}
    (hi : i ∈ N) (hj : j ∈ N) (sub : Under (y i) q) :
    covers i q (y j) = true := by
  have hit := List.all_eq_true.mp (List.all_eq_true.mp hy i hi) j hj
  exact List.all_eq_true.mpr fun g hg => decide_eq_true
    (Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp hit g hg)) (mono sub i))

def make (s a b p : Nat) : Allocation
  | 0 => s
  | 1 => a
  | 2 => b
  | 3 => p
  | _ => 0

def X := make 1 14 48 448
def X' := make 544 14 1 448
def Y := make 1 46 528 448
def Y' := make 528 46 1 448

def leOrder (y goal : Allocation) (i j : Nat) : Bool :=
  (decide (val 3 (y 3) < val 3 (goal 3))) ||
  (y 3 == goal 3 &&
  (decide (val i (y i) < val i (goal i)) ||
  (y i == goal i &&
  (decide (val j (y j) < val j (goal j)) ||
  (y j == goal j && decide (val 1 (y 1) ≤ val 1 (goal 1)))))))

def bounds (y : Allocation) : Bool :=
  leOrder y X 0 2 && leOrder y X' 2 0 &&
  (!filled y || (leOrder y Y 0 2 && leOrder y Y' 2 0))

def start (p : Nat) : Bool :=
  decide (val 3 448 ≤ val 3 p) && covers 0 (room p) p &&
    covers 1 (room p) p && covers 2 (room p) p

def two (p s : Nat) : Bool :=
  covers 0 s p && covers 1 (room (p ||| s)) p && covers 2 (room (p ||| s)) p

def three (p s b : Nat) : Bool :=
  covers 2 b p && covers 1 (room (p ||| s ||| b)) p && covers 0 s b && covers 2 b s

def last (p s b a : Nat) : Bool :=
  !covers 1 a p || !fair (make s a b p) || bounds (make s a b p)

def probe (p : Nat) : Bool :=
  !start p || each 10 (room p) fun s =>
  !two p s || each 10 (room (p ||| s)) fun b =>
  !three p s b || each 10 (room (p ||| s ||| b)) (last p s b)

def audit := each 10 1023 probe

set_option maxRecDepth 4500
set_option maxHeartbeats 3500000

theorem useGate {cond more : Bool} (h : (!cond || more) = true) (ok : cond = true) :
    more = true := (eitherB h).resolve_left (by simp [ok])

/-- Soundness of the pruned enumeration. Once a bundle has been
    selected, every remaining agent can at most get the whole residue.
    Such an upper bound must already cover every deletion of that bundle. -/
theorem audit_sound (test : audit = true) (x : Allocation)
    (hx : legal x = true) (hf : fair x = true) : bounds x = true := by
  by_cases low : val 3 (x 3) < val 3 448
  · simp [bounds,leOrder,X,Y,X',Y',make,low]
  have bp := bounded hx 3 (by decide)
  have bs := bounded hx 0 (by decide)
  have bb := bounded hx 2 (by decide)
  have ba := bounded hx 1 (by decide)
  have sp : Apart (x 0) (x 3) := disjoint hx (by decide) (by decide) (by decide)
  have bp' : Apart (x 2) (x 3) := disjoint hx (by decide) (by decide) (by decide)
  have ap : Apart (x 1) (x 3) := disjoint hx (by decide) (by decide) (by decide)
  have asli : Apart (x 1) (x 0) := disjoint hx (by decide) (by decide) (by decide)
  have bsl : Apart (x 2) (x 0) := disjoint hx (by decide) (by decide) (by decide)
  have ab : Apart (x 1) (x 2) := disjoint hx (by decide) (by decide) (by decide)
  have h0 := remains bs sp
  have h1 := remains ba ap
  have h2 := remains bb bp'
  have h12 := remains ba (disjBoth ap asli)
  have h20 := remains bb (disjBoth bp' bsl)
  have h10 := remains ba (disjBoth (disjBoth ap asli) ab)
  have beginTest : start (x 3) = true := by
    unfold start
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨decide_eq_true (Nat.le_of_not_lt low),floor hf (by decide) (by decide) h0⟩,
      floor hf (by decide) (by decide) h1⟩,floor hf (by decide) (by decide) h2⟩
  have second : two (x 3) (x 0) = true := by
    unfold two
    simp only [Bool.and_eq_true]
    exact ⟨⟨floor hf (by decide) (by decide) (Under.refl _),floor hf (by decide) (by decide) h12⟩,
      floor hf (by decide) (by decide) h20⟩
  have third : three (x 3) (x 0) (x 2) = true := by
    unfold three
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨floor hf (by decide) (by decide) (Under.refl _),floor hf (by decide) (by decide) h10⟩,
      floor hf (by decide) (by decide) (Under.refl _)⟩,
      floor hf (by decide) (by decide) (Under.refl _)⟩
  have hit := each_valid (n:=10) (f:=probe) bp bp (all_under bp) test
  unfold probe at hit
  have s := each_valid (n:=10) bs bs h0 (useGate hit beginTest)
  have b := each_valid (n:=10) bb bb h20 (useGate s second)
  have a := each_valid (n:=10) ba ba h10 (useGate b third)
  unfold last at a
  have okA : covers 1 (x 1) (x 3) = true := floor hf (by decide) (by decide) (Under.refl _)
  have done := (eitherB a).resolve_left (by
    change (!covers 1 (x 1) (x 3) || !fair x) ≠ true
    simp [okA,hf])
  exact done

theorem exhibits :
    legal X = true ∧ fair X = true ∧ filled X = false ∧
    legal X' = true ∧ fair X' = true ∧ filled X' = false ∧
    legal Y = true ∧ fair Y = true ∧ filled Y = true ∧
    legal Y' = true ∧ fair Y' = true ∧ filled Y' = true ∧
    leOrder X Y 0 2 = false ∧ leOrder X' Y' 2 0 = false := by decide

/- Both maximal partial and both maximal complete allocations have the
    explicit upper bounds above. The kernel checks the entire example. -/
set_option maxHeartbeats 14000000 in
theorem maximum (x : Allocation) (hx : legal x = true) (hf : fair x = true) :
    bounds x = true := by
  exact audit_sound (by decide) x hx hf

#print axioms maximum
#print axioms audit_sound
#print axioms exhibits

end Ten.Example
