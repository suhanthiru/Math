import Std

/-!
Finite lemma for the dense-pair argument. Starting at a fixed link, walk
around the first polygon. Slot 0 is unlinked. Slot j+1 maps to position j.
The growing list is stored backwards, including the initial slot 1.
-/
namespace Packing.Dense

abbrev Word := List Nat

def allowed (m x y : Nat) : Bool :=
  if x == 0 || y == 0 then x != y
  else x != y && x+1 != y && y+1 != x && !(x == 1 && y == m || y == 1 && x == m)

/-- First slots of the edges of the second polygon incident at x, as a bit mask. -/
def incident (m x : Nat) : Nat :=
  if x == 0 then 0 else (1 <<< (x-1)) ||| (1 <<< ((x+m-2)%m))

/-- Second-polygon edges meeting x or a neighbor of x. -/
def nearby (m x : Nat) : Nat :=
  if x == 0 then 0 else incident m x ||| (1 <<< (x%m)) ||| (1 <<< ((x+m-3)%m))

/-- Every second-polygon edge is close to the edge at the two middle slots. -/
def blocked (m a b c d : Nat) : Bool :=
  (incident m a ||| nearby m b ||| nearby m c ||| incident m d) == (1 <<< m) - 1

def step (m : Nat) (r : Word) (x : Nat) : Bool :=
  (x == 0 || !r.contains x) &&
  (match r with
  | [] => false
  | a :: _ => allowed m x a) &&
  match r with
  | a :: b :: c :: _ => blocked m x a b c
  | _ => true

/-- Include the seam, the three outstanding windows, and density on side two. -/
def close (m : Nat) (r : Word) : Bool :=
  match r, r.reverse with
  | a :: b :: c :: _, d :: e :: f :: _ =>
    allowed m d a && blocked m d a b c && blocked m e d a b && blocked m f e d a &&
    (List.range m).all (fun j => r.contains (j+1) || r.contains (((j+1)%m)+1))
  | _, _ => false

/-- Declarative domain of the classifier, by extending a word one slot
at a time. Its last parameter is the completed word in reverse order. -/
inductive Extends (m : Nat) : Nat → Word → Word → Prop
| done (r) (closed : close m r = true) : Extends m 0 r r
| add {k r s} (x : Nat) (bound : x ≤ m) (ok : step m r x = true)
    (tail : Extends m k (x :: r) s) : Extends m (k+1) r s

def search (m : Nat) (accept : Word → Bool) : Nat → Word → Bool
  | 0, r => !close m r || accept r.reverse
  | k+1, r => (List.range (m+1)).all fun x =>
      !step m r x || search m accept k (x :: r)

theorem search_complete {m k : Nat} {r s : Word} {accept : Word → Bool}
    (valid : Extends m k r s) (checked : search m accept k r = true) :
    accept s.reverse = true := by
  induction valid with
  | done r closed => simpa [search, closed] using checked
  | @add k r s x bound ok _ ih =>
    apply ih
    rw [search, List.all_eq_true] at checked
    have hx := checked x (List.mem_range.mpr (by omega))
    simpa [ok] using hx

def count (m : Nat) : Nat → Word → Nat
  | 0, r => if close m r then 1 else 0
  | k+1, r => ((List.range (m+1)).map fun x =>
      if step m r x then count m k (x :: r) else 0).sum

end Packing.Dense
