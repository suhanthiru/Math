import Table
/-!
The decoder and the rotation formula need not be trusted. The Boolean test
uses the actual resulting weights on all proper labeled words for all
choices of the one or two excluded indices, including repeated indices.
-/
namespace Removable
namespace Data

def decode (n : Nat) (s : String) : Array Int :=
  if s.isEmpty then #[] else
  (s.splitOn " ").foldl (fun out entry =>
    match entry.splitOn "," with
    | [i,z] => out.setIfInBounds (i.toNat?.getD 0) (z.toInt?.getD 0)
    | _ => out) (Array.replicate (n * 2^n) 0)

def cache : Array (Array (Array Int)) :=
  ((List.range 14).map fun n => (tableText.getD n #[]).map (decode n)).toArray

def exceptions (n a b : Nat) := if n%2 = 0 then [a] else [a,b]

def raw (n a b : Nat) : Weight :=
  let d := (n+b-a)%n
  let start := if n%2 = 0 || d ≤ n/2 then a else b
  let k := if n%2 = 0 then 0 else max 1 (min d (n-d))
  let row := (cache.getD n #[]).getD k #[]
  let width := 2^n
  let wrap := 2^start
  let high := n-start
  fun i m => row.getD (((n+i-start)%n)*width + (m >>> start) + ((m%wrap) <<< high)) 0

def weights (n a b : Nat) : Weight :=
  let exceptions' := exceptions n a b
  let f := raw n a b
  fun i m => if i ∈ exceptions' then 0 else f i m

theorem skips (n a b : Nat) : ∀ i ∈ exceptions n a b, ∀ m, weights n a b i m = 0 :=
  fun i h m => by simp [weights,h]

def passed (n : Nat) : Bool :=
  (List.range n).all fun a =>
    (List.range n).all fun b => certificate n (weights n a b)

end Data
end Removable
