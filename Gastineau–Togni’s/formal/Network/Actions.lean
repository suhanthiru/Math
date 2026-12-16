import Network.Expansion
import Packing.Book
import Packing.Incidence

/-!
A second finite check, this time in all orientations. This avoids
putting any assumption on how the symmetry reduction or the export
program acts on colors, chords, and the order of boundary slots.
-/
namespace Packing.Local
open Packing.Dense

def loose (w : Word) (i : Nat) : Bool :=
  if i < w.length then w[i]? == some 0 else !(w.contains (i+1-w.length))

def allowedChords (m : Nat) (w : Word) :=
  candidates w.length ((List.range (w.length+m)).filter (loose w))

def coversPorts (n : Nat) (g : Graph) (vs : List Nat) : Bool :=
  (List.range n).all fun i => vs.contains i || fullAt n g i

def pairPorts (n : Nat) (g : Graph) (vs : List Nat) : Bool :=
  match vs with
  | [i,j] => decide (3 ≤ n) && decide (i < n) && decide (j < n) && i != j &&
    (nbrs n g i).length == 2 && (nbrs n g j).length == 2
  | _ => false

/-- A local port is needed at every vertex without three internal neighbors. -/
def openVertices (n : Nat) (g : Graph) :=
  (List.range n).filter fun i => !(fullAt n g i)

theorem covers (n : Nat) (g : Graph) : coversPorts n g (openVertices n g) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  by_cases h : fullAt n g i = true
  · simp [h]
  rw [Bool.or_eq_true]
  exact .inl (List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hi,by simp [h]⟩))

def cert (n : Nat) (g : Graph) (a : Action) (c : List Nat) :=
  let vs := openVertices n g
  match a with
  | .P => n == 10 && renameOK 10 P g (fun i => c[i]?.getD 10)
  | .T => n == 12 && renameOK 12 T g (fun i => c[i]?.getD 12)
  | .reduce => pairPorts n g vs && verifyPaint g c &&
      c.count 3 == 1 && boundary g c vs true && buffer g c vs
  | .ordinary | .pack => verifyPaint g c && boundary g c vs false

def entryValid (m : Nat) (w : Word) (ch : Graph) (r : Entry) : Bool :=
  r.1 == ch && cert (w.length+m) (base m w ++ ch) r.2.1 r.2.2

def wordValid (m : Nat) (w : Word) (entries : List Entry) : Bool :=
  (matchings (allowedChords m w)).all fun ch => entries.any (entryValid m w ch)

def sectionBook : Nat → Nat → Book
  | 5, 5 => book5_5
  | 5, 7 => book5_7
  | 5, 9 => book5_9
  | 7, 7 => book7_7
  | 7, 9 => book7_9
  | 9, 9 => book9_9
  | 11, 11 => book11_11
  | _, _ => []

def checked (m : Nat) (pages : Book) := pages.all (fun r => wordValid m r.1 r.2)

theorem checked_append (m : Nat) (a b : Book) :
    checked m (a ++ b) = (checked m a && checked m b) := List.all_append

def validated (n m : Nat) :=
  let pages := sectionBook n m
  (orbitWords n m).all (fun w => (pages.map Prod.fst).contains w) &&
    checked m pages

theorem action (tested : (sizes.all fun p => validated p.1 p.2) = true)
    {n m : Nat} {w : Word} {ch : Graph}
    (size : (n,m) ∈ sizes) (orbit : w ∈ orbitWords n m)
    (matching : ch ∈ matchings (allowedChords m w)) :
    ∃ a c, cert (w.length+m) (base m w ++ ch) a c = true := by
  have h : validated n m = true := List.all_eq_true.mp tested _ size
  obtain ⟨mem,ok⟩ := andTrue h
  obtain ⟨⟨u,l⟩,ml,eq⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp mem w orbit))
  change u = w at eq
  subst u
  have test : wordValid m w l = true := List.all_eq_true.mp ok _ ml
  obtain ⟨r,_,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp test _ matching)
  exact ⟨_,_,(andTrue good).2⟩

#print axioms action
end Packing.Local
