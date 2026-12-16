/- Native runner for the additional four-token block proof. -/
import Bottom
open Lean Ten Ten.Semantics Ten.Bottom
namespace BottomReplay

abbrev Read := Except String
def ensure (b : Bool) (why : String) : Read Unit :=
  if b then .ok () else .error why

def literals (j : Json) : Read Clause := do
  let xs ← (← j.getArr?).toList.mapM Json.getInt?
  ensure (xs.all (fun l => l.natAbs > 1)) "invalid literal"
  return xs

def transfer (s : String) : Read Entry := do
  let cs := s.toList.toArray
  ensure (cs.size == 8) "eight owners required"
  let mut y := #[0,0,0,0]
  for j in [:8] do
    let c := cs[j]!.toNat
    ensure (48 ≤ c && c < 52) "unknown recipient"
    let i := c-48
    y := y.set! i (y[i]!+2^j)
  return .transfer (fun i => y[i]!)

def record (j : Json) (n : Nat) : Read Entry := do
  let ar ← j.getArr?
  ensure (ar.size ≥ 2 && ar.size ≤ 3) "record size"
  match ← ar[0]!.getStr? with
  | "F" =>
    ensure (ar.size == 2) "initial relation"
    return .fact (← literals ar[1]!)
  | "M" =>
    ensure (ar.size == 3 && (← ar[2]!.getNat?) == 0) "assignment record"
    transfer (← ar[1]!.getStr?)
  | "A" =>
    let xs ← literals ar[1]!
    let w ← if ar.size == 2 then pure (List.replicate xs.length (1:Int))
            else (← ar[2]!.getArr?).toList.mapM Json.getInt?
    ensure (w.length == xs.length) "weights"
    return .sum (xs.zip w)
  | "R" =>
    ensure (ar.size == 3) "inference"
    let ids ← (← ar[2]!.getArr?).toList.mapM Json.getNat?
    ensure (ids.all (· < n)) "nonhistorical reference"
    return .infer (← literals ar[1]!) ids
  | _ => throw "record tag"

def proof (j : Json) : Read Nat := do
  ensure ((← (← j.getObjVal? "bottom").getNat?) == 4) "wrong size"
  let ar ← (← j.getObjVal? "lines").getArr?
  let mut es := []
  for i in [:ar.size] do
    es := (← record ar[i]! i) :: es
  ensure (acceptsBlock es.reverse) "rejected"
  return ar.size

end BottomReplay
def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "provide one uncompressed proof")
  let s ← IO.FS.readFile path
  match Json.parse s >>= BottomReplay.proof with
  | .ok n => IO.println s!"PASS bottom4 {n}"; return 0
  | .error e => throw (IO.userError e)
