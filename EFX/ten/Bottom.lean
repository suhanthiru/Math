/- The independent bottom-four certificate. Four aggregate tokens 0..3
   and four physical extras 4..7. Same proof kernel as the ten-good files.
   The soundness theorem yields a successful word from the document. -/
import Document
open Ten Ten.Semantics
namespace Ten.Bottom

def ordering : Assumptions :=
  [[.gt 1 2 1],[.gt 2 4 1],[.gt 2 4 2],
   [.gt 3 8 1],[.gt 3 8 2],[.gt 3 8 4],
   [.gt 0 16 32],[.gt 0 32 64],[.gt 0 64 128]]

def ordered (u : Values) : Prop :=
  u 1 1 < u 1 2 ∧ u 2 1 < u 2 4 ∧ u 2 2 < u 2 4 ∧
  u 3 1 < u 3 8 ∧ u 3 2 < u 3 8 ∧ u 3 4 < u 3 8 ∧
  u 0 32 < u 0 16 ∧ u 0 64 < u 0 32 ∧ u 0 128 < u 0 64

theorem order_true {u : Values} (h : ordered u) : realizes u [] ordering := by
  obtain ⟨a,b,c,d,e,f,g,k,m⟩ := h
  intro l hl
  simp only [ordering,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Relation.holds,N,a,b,c,d,e,f,g,k,m]

def assignment (y : Allocation) : Bool :=
  legal y && (N.foldl (fun seen i => seen ||| y i) 0 == 255) &&
  N.all (fun i => (y i &&& 15) == 1 || (y i &&& 15) == 2 ||
                 (y i &&& 15) == 4 || (y i &&& 15) == 8)

def extras (b : Mask) := (items b).filter (fun h => decide (16 ≤ h))

def succeeds (u : Values) (y : Allocation) : Prop :=
  assignment y = true ∧ ∀ i, i ∈ N →
    u i (2^i) ≤ u i (y i) ∧
    ∀ j, j ∈ N → i ≠ j → ∀ h, h ∈ extras (y j) → u i (y j - h) ≤ u i (y i)

def extraTests (y : Allocation) (i : Nat) : Clause :=
  spread (fun j =>
    if i == j then [] else (extras (y j)).map fun h => cmp i (y j - h) (y i)) N

def row (y : Allocation) (i : Nat) : Clause :=
  cmp i (2^i) (y i) :: extraTests y i

def fails (y : Allocation) : Clause := norm (spread (row y) N)

theorem succeeds_of_false {w : Weights} (hw : ∀ j, 0 ≤ w j)
    (hd : distinct (scores w)) (y : Allocation) (ok : assignment y = true)
    (h : ¬ Sat (evaluation w []) (fails y)) : succeeds (scores w) y := by
  have leg := (both (both ok).1).1
  have hf := false_raw (eval_consistent w []) (eval_one w []) (spread (row y) N) h
  have hr := eval_reflects w [] hw hd
  refine ⟨ok, ?_⟩
  intro i hi
  have f : FalseAt (evaluation w []) (row y i) :=
    fun z hz => hf z (memSpread hi hz)
  have byy := bounded leg i hi
  have small : 2^i < 1024 := by
    simp only [N,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> decide
  constructor
  · apply Int.not_lt.mp
    intro hlt
    exact f _ (List.mem_cons.mpr (.inl rfl)) ((hr i hi _ _ small byy).mpr hlt)
  · intro j hj ne g hg
    have hlt : y j - g < 1024 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (bounded leg j hj)
    have hm : cmp i (y j - g) (y i) ∈ extraTests y i := by
      unfold extraTests
      apply memSpread hj
      simp only [ne,beq_iff_eq,if_false]
      exact List.mem_map.mpr ⟨g,hg,rfl⟩
    exact Int.not_lt.mp (fun contrary =>
      f _ (List.mem_cons.mpr (.inr hm)) ((hr i hi _ _ hlt byy).mpr contrary))

inductive Entry where
  | fact (c : Clause)
  | transfer (y : Allocation)
  | sum (ts : List Term)
  | infer (c : Clause) (ids : List Nat)

def compile : Entry → Step
  | .fact c => .given c
  | .transfer y => .given (fails y)
  | .sum ts => .dual ts
  | .infer c ids => .derived c ids

def permitted : Entry → Bool
  | .fact c => decide (c ∈ ordering.map encodeRow)
  | .transfer y => assignment y
  | _ => true

def acceptsBlock (es : List Entry) : Bool :=
  es.all permitted && accepts (es.map compile) #[]

theorem extension {w : Weights} (hw : ∀ j, 0 ≤ w j)
    (hd : distinct (scores w)) (h : ordered (scores w))
    (es : List Entry) (cert : acceptsBlock es = true) :
    ∃ y, Entry.transfer y ∈ es ∧ succeeds (scores w) y := by
  obtain ⟨admitAll,ok⟩ := both cert
  apply Classical.byContradiction
  intro no
  apply refutation (eval_interprets w [] hw hd) (eval_consistent w [])
       (eval_one w []) _ _ ok
  intro s hs
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
  have pe := List.all_eq_true.mp admitAll _ he
  cases e with
  | fact c =>
    exact encoded_true w [] hw hd _ (order_true h) c (of_decide_eq_true pe)
  | transfer y =>
    apply Classical.byContradiction
    intro fail
    exact no ⟨y,he,succeeds_of_false hw hd y pe fail⟩
  | sum _ => trivial
  | infer _ _ => trivial

#print axioms Ten.Bottom.extension
end Ten.Bottom
