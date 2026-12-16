"""Produce the finite Lean input for the five-port graph and witnesses.

The generator is untrusted. Lean checks the negative implication by an
LRAT certificate, checks that all requested positive states extend, and
checks both cut inequalities over all masks.
"""
from pathlib import Path
import json, gzip
from five_trees import POLE, PINS, BAD, require

def build():
    data=json.loads(gzip.decompress(Path('certificates/five_trees.json.gz').read_bytes()))['pole']
    require(data['internal_edges']==list(map(list,POLE)) and data['pins']==PINS and
            data['exceptional']==BAD==[18])
    edges=POLE+[(v,19+j) for j,v in enumerate(PINS)]
    stars=[[j for j,e in enumerate(edges) if v in e] for v in range(19)]
    require(all(len(s)==3 for s in stars))
    names=['one','two','three']
    text="""import Std

/-! Finite certificate for the five-port piece Q.
Edges 0..25 are internal, 26..30 are ports. Label 31 means no hole.
Generated with code/lean_pole.py. The data are checked below. -/
namespace Removable.Five
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1024

abbrev V := Fin 19
abbrev E := Fin 31
abbrev D := BitVec 2
abbrev Lab := E → D

"""
    for i,n in enumerate(names):
        text+=f'def {n} : V → E := {list(row[i] for row in stars)}.get\n'
    text+=f'def edges : List (Nat × Nat) :=\n  {POLE}\n'
    text+=f'def pins : List Nat := {PINS}\n'
    text+="""
def conserved (x : Lab) : Prop :=
  ∀ v : V, x (one v) ^^^ x (two v) ^^^ x (three v) = 0

def support (x : Lab) (h : Fin 32) : Prop :=
  ∀ i : E, x i = 0 ↔ i.val = h.val

/-- For every conserved labeling nonzero off the exceptional edge,
equality of the pair is equivalent to nonvanishing on that edge. -/
theorem negative (x : Lab) (ok : conserved x)
    (nz : ∀ i : E, i ≠ 18 → x i ≠ 0) :
    x 26 = x 27 ↔ x 18 ≠ 0 := by
"""
    for j,(a,b,c) in enumerate(stars):
        text+=f'  have e{j} : x {a} ^^^ x {b} ^^^ x {c} = 0 := ok {j}\n'
    for j in range(31):
        if j!=18:text+=f'  have n{j} := nz {j} (by decide)\n'
    text+="""  clear ok nz
  bv_check "Five.lean-Removable.Five.negative-83-2.lrat"

#print axioms negative

/-- Incidence of an edge or port in the endpoint description of Q. -/
def incident (v : V) (i : E) : Bool :=
  if i.val < 26 then
    match edges[i.val]? with
    | some (u, w) => v.val == u || v.val == w
    | none => false
  else
    pins[i.val - 26]? == some v.val

/-- Relate the three-term conservation equations to the edge and port
lists used to check cuts. This finite comparison uses kernel reduction. -/
theorem stars :
    edges.length = 26 ∧ pins.length = 5 ∧
    (∀ v : V, one v ≠ two v ∧ one v ≠ three v ∧ two v ≠ three v ∧
      ∀ i : E, incident v i = true ↔ i = one v ∨ i = two v ∨ i = three v) := by
  decide +kernel

#print axioms stars

def requested (h : Fin 32) (a b c d : Fin 4) : Prop :=
  a ≠ 0 ∧
  (((h.val < 26 ∨ h = 31) ∧ h ≠ 18 ∧
    b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∨
   (h = 28 ∧ b = 0 ∧ c = d ∧ c ≠ 0) ∨
   (h = 29 ∧ c = 0 ∧ b = d ∧ b ≠ 0) ∨
   (h = 30 ∧ d = 0 ∧ b = c ∧ b ≠ 0))

def realizes (x : Lab) (h : Fin 32) (a b c d : Fin 4) : Prop :=
  x 26 = BitVec.ofNat 2 a.val ∧ x 27 = BitVec.ofNat 2 a.val ∧
  x 28 = BitVec.ofNat 2 b.val ∧ x 29 = BitVec.ofNat 2 c.val ∧
  x 30 = BitVec.ofNat 2 d.val ∧ support x h ∧ conserved x

def unpack (w : Nat) (j : E) : D :=
  BitVec.ofNat 2 (w >>> (2*j.val))

instance (h : Fin 32) (a b c d : Fin 4) : Decidable (requested h a b c d) := by
  unfold requested
  infer_instance

instance (x : Lab) (h : Fin 32) (a b c d : Fin 4) : Decidable (realizes x h a b c d) := by
  unfold realizes support conserved
  infer_instance

def table : List Nat :=
  ["""
    words=[sum(int(v)<<(2*j) for j,v in enumerate(labels+ports))
           for h,ports,labels in data['witnesses']]
    require(len(words)==len(set(words))==495)
    text+=',\n   '.join(', '.join(map(str,words[j:j+4])) for j in range(0,len(words),4))
    text+=""" ]

theorem positive (h : Fin 32) (a b c d : Fin 4)
    (r : requested h a b c d) : ∃ x : Lab, realizes x h a b c d := by
  have t : ∀ j : Fin 32, ∀ w x y z : Fin 4, requested j w x y z →
      (table.any fun k => decide (realizes (unpack k) j w x y z)) = true := by
    native_decide
  obtain ⟨k, _, proof⟩ := List.any_eq_true.mp (t h a b c d r)
  exact ⟨unpack k, of_decide_eq_true proof⟩

#print axioms positive

def card (s : Nat) := (List.range 19).countP (fun i => s.testBit i)
def internal (s : Nat) :=
  edges.countP (fun e => s.testBit e.1 != s.testBit e.2)
def ports (s : Nat) := pins.countP (fun i => s.testBit i)

def cutBound (s : Nat) : Prop :=
  (0 < card s → card s < 19 → 2 ≤ internal s) ∧
  (3 ≤ card s → 5 ≤ internal s + ports s)

theorem cuts (s : Nat) (small : s < 2^19) : cutBound s := by
  have h : ∀ a : Fin 512, ∀ b : Fin 1024, cutBound (1024*a.val+b.val) := by
    unfold cutBound
    native_decide
  have k := h ⟨s / 1024, by omega⟩ ⟨s % 1024, by omega⟩
  change cutBound (1024*(s/1024)+s%1024) at k
  rwa [Nat.div_add_mod] at k

#print axioms cuts
end Removable.Five
"""
    return text

if __name__=='__main__':
    Path('lean/Five.lean').write_text(build(),encoding='utf-8')
