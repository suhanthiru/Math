/- Standalone Lean replay of a decompressed JSON certificate.
   The verified kernel in Kernel.lean checks the arithmetic and RUP sequence.
   Document.lean proves the checker sound for typed inequalities and assignments.
   Pattern.lean supplies and justifies the context at any named cycle. -/
import Solution
open Lean Ten Ten.Semantics

namespace Replay

abbrev Read := Except String
abbrev State := Ten.Pattern.State

def ensure (b : Bool) (msg : String) : Read Unit :=
  if b then .ok () else .error msg

def digit (c : Char) : Nat := c.toNat - '0'.toNat
def hexDigit (c : Char) : Nat :=
  if '1' ≤ c && c ≤ '9' then digit c
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat) else 16

/- Use base-four counters for both size and mark vectors. Rather than
   normalizing by a set of rotations, discard any nonminimal rotation
   at generation time. Sort the complementary (at most two) vertices. -/
def patternKey (s t : Array Nat) (d : Nat) : Nat := Id.run do
  let mut key := 0
  for k in [:t.size] do
    let j := (d+k) % t.size
    key := 100*key + 10*s[j]! + t[j]!
  return key

def inventory (unrestricted : Bool) : Nat × List String := Id.run do
  let mut count := 0
  let mut left := []
  for a in [:256] do
    let sz := N.map fun k => 1 + a / 4^k % 4
    if sz.foldl (·+·) 0 != 9 || (sz.filter (· == 1)).length > 1 then continue
    let s := sz.toArray
    for n in [2:5] do
      if n == 2 && s[2]! > s[3]! then continue
      let cyc := List.range n
      for b in [:(4^n)] do
        let tags := cyc.map fun j => b / 4^j % 4
        let t := tags.toArray
        if (!unrestricted && (tags.filter (· > 0)).length < 2) || cyc.any (fun j => t[j]! ≥ s[j]!) then continue
        if cyc.any (fun d => patternKey s t d < patternKey s t 0) then continue
        count := count + 1
        let mut cost := 0
        for j in cyc do
          let i := (j+n-1)%n
          if t[j]! > 0 && (t[i]! == 0 || s[i]! != t[i]!+1 || t[j]! != 1) then
            cost := cost+1
        if unrestricted || cost ≥ 2 then
          let off := String.mk (List.replicate (4-n) 'x')
          let code := "T" ++ String.join (sz.map toString) ++ "s" ++
                      String.join (tags.map toString) ++ off
          left := code :: left
  return (count,left)

def preliminary : List String := Id.run do
  let mut codes := []
  for a in [1:7] do for b in [a:7] do for c in [b:7] do for d in [c:7] do
    if a+b+c+d ≤ 9 && (a+b+c+d < 9 || b == 1) then
      codes := s!"T{a}{b}{c}{d}sxxxx" :: codes
  return codes

def state (code : String) (o r : Nat) : Read State := do
  let cs := code.toList.toArray
  ensure (cs.size == 10 && cs[0]! == 'T' && cs[5]! == 's') "invalid case identifier"
  ensure (o ≤ 4 && (r == 2 || r == 7)) "invalid role or priority"
  let mut offset := 0
  let mut xs := #[]
  let mut tags := #[]
  for j in N do
    let a := digit cs[j+1]!
    ensure (a ≥ 1 && a ≤ 6) "bad old bundle"
    xs := xs.push ((2^a - 1) * 2^offset)
    offset := offset+a
    let t := cs[j+6]!
    if t != 'x' then
      ensure (tags.size == j && t.toNat ≥ 48 && digit t < a) "bad cycle label"
      tags := tags.push (digit t)
  if tags.isEmpty then
    ensure (offset ≤ 9 && o == 4) "preliminary shape"
  else
    ensure (offset == 9 && tags.size ≥ 2) "old inventory"
  return ⟨xs,tags,o,r == 7⟩

def menu (s : State) (word : String) (gate : Nat) : Read Bid := do
  let cs := word.toList.toArray
  ensure (cs.size == 10 || cs.size == 11) "ownership string"
  let mut y := #[0,0,0,0]
  let mut complete := true
  for j in [:10] do
    let a := cs[j]!
    ensure (a.toNat ≥ 48 && a.toNat ≤ 52) "owner"
    let i := digit a
    if i == 4 then complete := false
    else y := y.set! i (y[i]!+2^j)
  let singleton := ((cs.toList.take 10).filter (· == '4')).length == 9
  ensure (y.all (· != 0) || (singleton && s.prior && gate ≥ 2 && gate < 26))
    "empty competing bundle"
  if !complete && s.prior then ensure (gate == 0 || (gate ≥ 2 && gate < 26)) "priority gate"
  else ensure (gate == 0) "unexpected priority"
  let mask := if cs.size == 11 then hexDigit cs[10]! else 0
  ensure (mask < 16) "projection mask"
  let b : Bid := ⟨fun i => y[i]!,mask,gate⟩
  return b

def eqClause (a b : Clause) : Bool := a.length == b.length && a.all (fun z => b.contains z)
def literals (j : Json) : Read Clause := do
  let xs ← (← j.getArr?).toList.mapM Json.getInt?
  ensure (xs.all (fun l => l.natAbs > 1)) "invalid literal"
  return xs
def readLine (s : State) (facts : List Clause) (j : Json) : Read Line := do
  let ar ← j.getArr?
  ensure (ar.size ≥ 2 && ar.size ≤ 3) "proof record"
  match ← ar[0]!.getStr? with
  | "F" =>
    let c ← literals ar[1]!
    ensure (ar.size == 2 && c.eraseDups.length == c.length) "malformed fact"
    match facts.find? (eqClause c) with
    | none => throw "bad fact"
    | some q => return .fact q
  | "M" =>
    ensure (ar.size == 3) "menu"
    return .bid (← menu s (← ar[1]!.getStr?) (← ar[2]!.getNat?))
  | "A" =>
    let xs ← literals ar[1]!
    let w ← if ar.size == 2 then pure (List.replicate xs.length (1:Int))
            else (← ar[2]!.getArr?).toList.mapM Json.getInt?
    ensure (w.length == xs.length) "weights"
    return .sum (xs.zip w)
  | "R" =>
    ensure (ar.size == 3) "proof step"
    return .infer (← literals ar[1]!) (← (← ar[2]!.getArr?).toList.mapM Json.getNat?)
  | _ => throw "unknown proof record"

def replay (j : Json) : Read (String × Nat × State) := do
  let code ← (← j.getObjVal? "case").getStr?
  let s ← state code (← (← j.getObjVal? "order").getNat?) (← (← j.getObjVal? "rule").getNat?)
  let assumptions := Ten.Pattern.context s
  let facts := assumptions.map encodeRow
  let ar ← (← j.getObjVal? "lines").getArr?
  let mut steps : List Line := []
  for r in ar do steps := (← readLine s facts r) :: steps
  ensure (Ten.Pattern.checks s steps.reverse) "rejected by kernel"
  return (code,ar.size,s)

end Replay

def main (args : List String) : IO UInt32 := do
  let (count,keys) := Replay.inventory false
  if count != 142 || keys.length != 87 || keys.eraseDups.length != 87 then
    throw (IO.userError s!"bad inventory {count}, {keys.length}")
  let joint := args.head? == some "--ledger"
  let early := args.head? == some "--early"
  let direct := args.head? == some "--direct"
  let args := if early || direct || joint then args.drop 1 else args
  let (allCount,allKeys) := Replay.inventory true
  if allCount != 260 || allKeys.eraseDups.length != 260 ||
      !keys.all (fun k => allKeys.contains k) then
    throw (IO.userError "bad unrestricted inventory")
  if args == ["--test-coverage"] then
    let names := Replay.preliminary ++ allKeys
    let mut states : List (String × Replay.State) := []
    for k in names do
      match Replay.state k 4 7 with
      | .ok state => states := (k,state) :: states
      | .error e => throw (IO.userError e)
    unless Ten.Inventory.coverage (states.map Prod.snd) do
      throw (IO.userError "coverage test failed")
    for omit in ["T1111sxxxx","T1332s012x"] do
      if Ten.Inventory.coverage ((states.filter (fun r => r.1 != omit)).map Prod.snd) then
        throw (IO.userError s!"missed missing case {omit}")
    IO.println "Layout test only. Complete inventory passed, two incomplete inventories rejected."
    return 0
  let keys := if joint then Replay.preliminary ++ allKeys
              else if early then Replay.preliminary
              else if direct then allKeys.filter (fun k => !keys.contains k)
              else keys
  if early && (keys.length != 15 || keys.eraseDups.length != 15) then
    throw (IO.userError "bad preliminary inventory")
  if args == ["--list"] then
    for k in keys do IO.println k
    return 0
  let checkAll := args.head? == some "--all"
  let files := if checkAll then args.drop 1 else args
  if files.isEmpty then throw (IO.userError "expected one or more uncompressed proof files")
  let mut missing := keys
  let mut total := 0
  let mut states : List Replay.State := []
  for f in files do
    let s ← IO.FS.readFile f
    match (Json.parse s >>= Replay.replay) with
    | .ok (code,n,state) =>
      states := state :: states
      if !missing.contains code then throw (IO.userError s!"unknown or duplicate case {code}")
      missing := missing.erase code
      total := total + n
      IO.println s!"PASS {code} {n}"
      (← IO.getStdout).flush
    | .error e => throw (IO.userError s!"{f}: {e}")
  if joint then
    if !missing.isEmpty then throw (IO.userError s!"missing {missing.length} cases")
    unless Ten.Inventory.coverage states do throw (IO.userError "coverage test failed")
    IO.println s!"Passed all 275 files, {total} steps. Checked every ordered size, predecessor and tag vector."
  else if early then
    IO.println s!"Passed {15-missing.length} of 15 preliminary shapes, {total} steps"
  else if direct then
    IO.println s!"Passed {173-missing.length} of 173 direct cycles, {total} steps"
  else
    IO.println s!"Passed {87-missing.length} of 87 residual cases from {count} patterns, {total} steps"
  if checkAll && !missing.isEmpty then throw (IO.userError s!"missing {missing.length} cases")
  return 0
