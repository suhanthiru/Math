/- A replayer for the entire trace language. This layer does not trust
   a preassembled list of premises: each fact record is taken from the
   context, and each bid is checked and compiled inside the test. -/
import Interpretation
open Ten
namespace Ten.Semantics

inductive Relation
  | gt (i a b : Nat)
  | order (k : Nat) (positive : Bool)

abbrev Assumptions := List (List Relation)

def Relation.holds (u : Values) (π : List Nat) : Relation → Prop
  | .gt i a b => i ∈ N ∧ a < 1024 ∧ b < 1024 ∧ u i b < u i a
  | .order k positive =>
    k < 24 ∧ (positive = true ↔ π = ords[k]!.toList)

def Relation.encode : Relation → Int
  | .gt i a b => cmp i a b
  | .order k positive =>
    if positive then Int.ofNat (k+2) else -Int.ofNat (k+2)

def encodeRow (l : List Relation) : Clause := norm (l.map Relation.encode)

def realizes (u : Values) (π : List Nat) (a : Assumptions) : Prop :=
  ∀ l, l ∈ a → ∃ r, r ∈ l ∧ r.holds u π

theorem order_pos (w : Weights) (π : List Nat) {k : Nat} (hk : k < 24)
    (h : π = ords[k]!.toList) : evaluation w π (Int.ofNat (k+2)) := by
  change evaluation w π (↑(k+2) : Int)
  have h1 : 0 < (↑(k+2) : Int) := by omega
  have h2 : (↑(k+2) : Int) ≠ 0 := by omega
  have h3 : k+2 < 26 := by omega
  have h4 : k+2-2 = k := by omega
  simp only [evaluation,Int.natAbs_ofNat,h1,h2,h3,h4,if_true,if_false]
  exact ⟨fun _ => .inr ⟨by omega, h⟩,fun _ => trivial⟩

theorem holds_true (w : Weights) (π : List Nat) (hw : ∀ j, 0 ≤ w j)
    (hd : distinct (scores w)) (r : Relation) (h : r.holds (scores w) π) :
    evaluation w π r.encode := by
  cases r with
  | gt i a b =>
    obtain ⟨hi,ha,hb,hlt⟩ := h
    exact (eval_reflects w π hw hd _ hi _ _ ha hb).mpr hlt
  | order k positive =>
    obtain ⟨hk,hp⟩ := h
    cases positive with
    | true => exact order_pos w π hk (hp.mp rfl)
    | false =>
      apply Classical.byContradiction
      intro he
      have heq := eval_priorities w π (k+2) (by omega) (by omega) he
      rw [Nat.add_sub_cancel] at heq
      exact Bool.false_ne_true (hp.mpr heq)

theorem encoded_true (w : Weights) (π : List Nat) (hw : ∀ j, 0 ≤ w j)
    (hd : distinct (scores w)) (a : Assumptions) (hr : realizes (scores w) π a)
    (c : Clause) (hc : c ∈ a.map encodeRow) : Sat (evaluation w π) c := by
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
  obtain ⟨r,hm,h⟩ := hr l hl
  have he := holds_true w π hw hd r h
  have hn : r.encode ≠ -1 := by
    intro hx
    rw [hx] at he
    exact eval_consistent w π 1 (eval_one w π) he
  exact ⟨r.encode,memNorm (List.mem_map.mpr ⟨r,hm,rfl⟩) hn,he⟩

inductive Line
  | fact (c : Clause)
  | bid (b : Bid)
  | sum (ts : List Term)
  | infer (c : Clause) (ids : List Nat)

def Line.step (x : Allocation) : Line → Step
  | .fact c => .given c
  | .bid b => .given (offered x b)
  | .sum ts => .dual ts
  | .infer c ids => .derived c ids

def Line.ok (x : Allocation) (facts : List Clause) : Line → Bool
  | .fact c => decide (c ∈ facts)
  | .bid b => usable x b
  | _ => true

def acceptsFile (x : Allocation) (a : Assumptions) (ls : List Line) : Bool :=
  let facts := a.map encodeRow
  legal x && ls.all (Line.ok x facts) && accepts (ls.map (Line.step x)) #[]

theorem file_sound {w : Weights} {π : List Nat} {x : Allocation}
    (hw : ∀ j, 0 ≤ w j) (hd : distinct (scores w))
    (perm : ∀ i, i ∈ π ↔ i ∈ N)
    (a : Assumptions) (ls : List Line)
    (hr : realizes (scores w) π a)
    (ok : acceptsFile x a ls = true) :
    ¬ terminal (scores w) x π := by
  unfold acceptsFile at ok
  obtain ⟨ok1,ok2⟩ := both ok
  obtain ⟨hx,good⟩ := both ok1
  apply excludes_case hw hd perm hx (encoded_true w π hw hd a hr) _ ok2
  intro s hs
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
  have hc := List.all_eq_true.mp good l hl
  cases l with
  | fact c => exact Or.inl (of_decide_eq_true hc)
  | bid b => exact Or.inr ⟨b,hc,rfl⟩
  | sum _ => trivial
  | infer _ _ => trivial

#print axioms file_sound
end Ten.Semantics
