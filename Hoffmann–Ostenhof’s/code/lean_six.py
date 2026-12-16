"""Generate the Lean 4.19 finite proof about the (3,3)-pole.
Use --discover in a working copy to ask Lean for fresh LRAT certificates.
"""
import argparse,json
from pathlib import Path
from six_pole import Y,PINS,need,FILE

def build(discover=False):
    cert=json.loads(FILE.read_bytes())
    need(cert['edges']==list(map(list,Y)) and cert['pins']==PINS)
    triples=[[i for i,e in enumerate(Y+[(p,28+j)for j,p in enumerate(PINS)])if v in e]for v in range(28)]
    need(all(len(z)==3 for z in triples))
    text="""import Std

/-! The 28-vertex (3,3)-pole. The 39 internal edges are followed by
six ports in two triples. The program code/lean_six.py supplies data.
The finite assertions below check them. -/
namespace Removable.Six
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 2048

abbrev V := Fin 28
abbrev E := Fin 45
abbrev D := BitVec 2
abbrev Lab := E → D

"""
    for i,name in enumerate(['one','two','three']):
        text+=f'def {name} : V → E := {list(t[i] for t in triples)}.get\n'
    text+=f'def edges : List (Nat × Nat) :=\n  {Y}\n'
    text+=f'def pins : List Nat := {PINS}\n'
    text+="""
def conserved (x : Lab) : Prop :=
  ∀ v : V, x (one v) ^^^ x (two v) ^^^ x (three v) = 0

def support (x : Lab) (h : Nat) : Prop :=
  ∀ i : E, x i = 0 ↔ i.val = h

theorem proper (x : Lab) (ok : conserved x) (nz : ∀ i, x i ≠ 0) :
    x 39 ^^^ x 40 ^^^ x 41 = x 42 ^^^ x 43 ^^^ x 44 ∧
    x 39 ^^^ x 40 ^^^ x 41 ≠ 0 := by
"""
    def bv(s,label):
        if discover:return '  bv_decide?\n'
        return f'  bv_check "Six.lean-Removable.Six.{label}-{s.count(chr(10))+1}-2.lrat"\n'
    for i,(a,b,c) in enumerate(triples):
        text+=f'  have h{i} : x {a} ^^^ x {b} ^^^ x {c} = 0 := ok {i}\n'
    for j in range(45):
        text+=f'  have n{j} := nz {j}\n'
    text+='  clear ok nz\n'
    text+=bv(text,'proper')
    text+="""
#print axioms proper

def incident (v : V) (i : E) : Bool :=
  if i.val < 39 then
    match edges[i.val]? with
    | some (u,w) => v.val == u || v.val == w
    | none => false
  else pins[i.val - 39]? == some v.val

theorem stars :
    edges.length = 39 ∧ pins.length = 6 ∧ pins.Nodup ∧
    (∀ i ∈ pins, i < 28) ∧
    (∀ e ∈ edges, e.1 ≠ e.2 ∧ e.1 < 28 ∧ e.2 < 28 ∧
      (e.1 ∉ pins ∨ e.2 ∉ pins)) ∧
    (∀ v : V, one v ≠ two v ∧ one v ≠ three v ∧ two v ≠ three v ∧
      ∀ i : E, incident v i = true ↔ i = one v ∨ i = two v ∨ i = three v) := by
  decide +kernel

#print axioms stars

/-- Counts in these two expressions never exceed 45. -/
def wt (b : Bool) : BitVec 6 := if b then 1 else 0
"""
    # A balanced tree avoids stack and simplifier limits. Each leaf is a
    # comparison of two bits, or a terminal/vertex bit.
    def balanced(a):
        if len(a)==1:return a[0]
        k=len(a)//2
        return '('+balanced(a[:k])+' +\n    '+balanced(a[k:])+')'
    text+='def order (s : BitVec 28) : BitVec 6 :=\n  '+balanced([f'wt (s.getLsbD {i})'for i in range(28)])+'\n'
    text+='def boundary (s : BitVec 28) : BitVec 6 :=\n  '+balanced([f'wt (s.getLsbD {i} != s.getLsbD {j})'for i,j in Y]+[f'wt (s.getLsbD {j})'for j in PINS])+'\n'
    text+="""
theorem cuts (s : BitVec 28) (big : 4 ≤ order s) : 6 ≤ boundary s := by
  unfold order wt at big
  unfold boundary wt
"""
    text+=bv(text,'cuts')
    text+="""
#print axioms cuts

def unpack (w : Nat) (j : E) : D := BitVec.ofNat 2 (w >>> (2*j.val))
def label (p : Fin 4096) (i : Nat) : D := BitVec.ofNat 2 (p.val >>> (2*i))

def requested (hole : Fin 7) (p : Fin 4096) : Prop :=
  (∀ i : Fin 6, label p i.val = 0 ↔ i.val = hole.val) ∧
  label p 0 ^^^ label p 1 ^^^ label p 2 = label p 3 ^^^ label p 4 ^^^ label p 5 ∧
  label p 0 ^^^ label p 1 ^^^ label p 2 ≠ 0 ∧
  (hole.val < 3 → label p 4 = label p 5) ∧
  (3 ≤ hole.val → hole.val < 6 → label p 1 = label p 2)

def realizes (x : Lab) (h : Fin 7) (p : Fin 4096) : Prop :=
  x 39 = label p 0 ∧ x 40 = label p 1 ∧ x 41 = label p 2 ∧
  x 42 = label p 3 ∧ x 43 = label p 4 ∧ x 44 = label p 5 ∧
  support x (39+h.val) ∧ conserved x

def repairs (x : Lab) (h : Fin 39) (a : D) : Prop :=
  x 39 = a ∧ x 42 = a ∧ x 40 = x 41 ∧ x 43 = x 44 ∧
  support x h.val ∧ conserved x

instance (h : Fin 7) (p : Fin 4096) : Decidable (requested h p) := by
  unfold requested
  infer_instance
instance (x : Lab) (h : Fin 7) (p : Fin 4096) : Decidable (realizes x h p) := by
  unfold realizes support conserved
  infer_instance
instance (x : Lab) (h : Fin 39) (a : D) : Decidable (repairs x h a) := by
  unfold repairs support conserved
  infer_instance

def table : List Nat :=
  ["""
    labels=[sum(a<<(2*i) for i,a in enumerate(f+p)) for h,p,f in cert['witnesses']]
    need(len(set(labels))==len(labels)==372)
    text+=',\n   '.join(', '.join(map(str,labels[j:j+3]))for j in range(0,len(labels),3))
    text+=""" ]

theorem positive (h : Fin 7) (p : Fin 4096) (r : requested h p) :
    ∃ x : Lab, realizes x h p := by
  have t : ∀ i : Fin 7, ∀ p : Fin 4096, requested i p →
      (table.any fun w => decide (realizes (unpack w) i p)) = true := by
    native_decide
  obtain ⟨k, _, proof⟩ := List.any_eq_true.mp (t h p r)
  exact ⟨unpack k, of_decide_eq_true proof⟩

theorem internal (h : Fin 39) (a : Fin 4) (ne : a ≠ 0) :
    ∃ x : Lab, repairs x h (BitVec.ofNat 2 a.val) := by
  have t : ∀ i : Fin 39, ∀ c : Fin 4, c ≠ 0 →
      (table.any fun w => decide (repairs (unpack w) i (BitVec.ofNat 2 c.val))) = true := by
    native_decide
  obtain ⟨k, _, proof⟩ := List.any_eq_true.mp (t h a ne)
  exact ⟨unpack k, of_decide_eq_true proof⟩

#print axioms positive
#print axioms internal
end Removable.Six
"""
    return text

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--discover',action='store_true')
    Path('lean/Six.lean').write_text(build(parser.parse_args().discover),encoding='utf-8')
