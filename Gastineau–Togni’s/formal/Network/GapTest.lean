import Network.GapData

/-! For each legal matching either the common color at all ports
suffices or an interchange begins at s. A path reaching no further
port is encoded by t = s. The independent switch at zero is optional. -/
namespace Packing.Gaps
open Dense Local

def atPort (s t : Nat) (flip : Bool) (i : Nat) : Nat :=
  if i = 0 then (if flip then 1 else 0) else (if i = s ∨ i = t then 1 else 0)

def fresh (g : Graph) (ports : List Nat) (s t : Nat) (flip : Bool) (c : List Nat) :=
  ports.all fun i => (g.zip c).all fun (e,a) =>
    !touches e i || a != atPort s t flip i

def Ready (g : Graph) (ports : List Nat) (s t : Nat) :=
  ∃ flip c, packing g c = true ∧ c.count 3 ≤ 1 ∧ fresh g ports s t flip c = true

def response (g : Graph) (ports : List Nat) (s t : Nat) (options : Options) : Bool :=
  options.any fun (flip,c) =>
    packing g c && c.count 3 ≤ 1 && fresh g ports s t flip c

def testAt (n : Nat) (g : Graph) (ports : List Nat) (s : Nat) (options : Options) : Bool :=
  if s == 0 then response g ports 0 0 options
  else s < n && (nbrs n g s).length == 2 &&
    ports.all fun t => t == 0 || response g ports s t options

def caseOK (w : Word) (ch : Graph) : Bool :=
  let g := base 5 w ++ ch
  let n := w.length + 5
  let ports := unused n g
  coversPorts n g ports &&
    data.any fun (z,extra,s,ops) => z == w && extra == ch && testAt n g ports s ops

def possible (ch : Graph) : Bool :=
  ch.all fun e => e.1 != 0 && e.1+1 != e.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
theorem all_cases :
    (words.all fun w => (matchings (allowedChords 5 w)).all fun ch =>
      !possible ch || caseOK w ch) = true := by
  decide +kernel

theorem response_ok {g : Graph} {ports : List Nat} {s t : Nat} {opts : Options}
    (h : response g ports s t opts = true) : Ready g ports s t := by
  obtain ⟨⟨flip,c⟩,_,ok⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨_,_,ok.1.1,ok.1.2,ok.2⟩

def Answers (n : Nat) (g : Graph) (ports : List Nat) : Prop :=
  coversPorts n g ports = true ∧
  (Ready g ports 0 0 ∨ ∃ s, s ≠ 0 ∧ s < n ∧ (nbrs n g s).length = 2 ∧
    ∀ t ∈ ports, t ≠ 0 → Ready g ports s t)

theorem certified {w : Word} {ch : Graph} (hw : w ∈ words)
    (hm : ch ∈ matchings (allowedChords 5 w)) (hp : possible ch = true) :
    Answers (w.length+5) (base 5 w ++ ch) (unused (w.length+5) (base 5 w ++ ch)) := by
  have v := List.all_eq_true.mp (List.all_eq_true.mp all_cases w hw) ch hm
  simp only [hp,Bool.not_true,Bool.false_or,caseOK,Bool.and_eq_true] at v
  refine ⟨v.1,?_⟩
  obtain ⟨⟨z,extra,s,ops⟩,_,ok⟩ := List.any_eq_true.mp v.2
  simp only [Bool.and_eq_true,beq_iff_eq,testAt] at ok
  have h := ok.2
  split at h
  · exact .inl (response_ok h)
  next nz =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    refine .inr ⟨s,nz,h.1.1,h.1.2,?_⟩
    intro t ht ne
    have u := List.all_eq_true.mp h.2 _ ht
    simp only [Bool.or_eq_true,beq_iff_eq] at u
    exact response_ok (u.resolve_left ne)

#print axioms certified
end Packing.Gaps
