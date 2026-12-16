/- Lean 4.12.0, no Mathlib. Run with lean Laderman.lean.
   Every list element uses the same row-major convention as laderman.json.
   We verify equality of the coefficients as integers. -/
namespace MatMul3

abbrev Term := List Int × List Int × List Int

def laderman : List Term := [
  ([-1,1,1,-1,1,0,0,1,1], [0,0,0,0,1,0,0,0,0], [0,1,0,0,0,0,0,0,0]),
  ([1,0,0,1,0,0,0,0,0], [0,1,0,0,1,0,0,0,0], [0,0,0,1,1,0,0,0,0]),
  ([0,0,0,0,1,0,0,0,0], [1,-1,0,1,-1,-1,1,0,-1], [0,0,0,1,0,0,0,0,0]),
  ([-1,0,0,-1,1,0,0,0,0], [-1,1,0,0,1,0,0,0,0], [0,-1,0,1,1,0,0,0,0]),
  ([0,0,0,-1,1,0,0,0,0], [-1,1,0,0,0,0,0,0,0], [0,1,0,0,-1,0,0,0,0]),
  ([-1,0,0,0,0,0,0,0,0], [1,0,0,0,0,0,0,0,0], [-1,-1,-1,1,1,0,1,0,1]),
  ([1,0,0,0,0,0,1,1,0], [1,0,-1,0,0,1,0,0,0], [0,0,-1,0,0,0,1,0,1]),
  ([1,0,0,0,0,0,1,0,0], [0,0,-1,0,0,1,0,0,0], [0,0,0,0,0,0,-1,0,-1]),
  ([0,0,0,0,0,0,1,1,0], [1,0,-1,0,0,0,0,0,0], [0,0,1,0,0,0,0,0,-1]),
  ([1,1,-1,0,-1,1,1,1,0], [0,0,0,0,0,1,0,0,0], [0,0,1,0,0,0,0,0,0]),
  ([0,0,0,0,0,0,0,1,0], [-1,0,1,1,-1,-1,-1,1,0], [0,0,0,0,0,0,1,0,0]),
  ([0,0,1,0,0,0,0,1,1], [0,0,0,0,1,0,1,-1,0], [0,-1,0,0,0,0,1,1,0]),
  ([0,0,1,0,0,0,0,0,1], [0,0,0,0,-1,0,0,1,0], [0,0,0,0,0,0,1,1,0]),
  ([0,0,1,0,0,0,0,0,0], [0,0,0,0,0,0,1,0,0], [1,1,1,1,0,1,-1,-1,0]),
  ([0,0,0,0,0,0,0,-1,-1], [0,0,0,0,0,0,-1,1,0], [0,1,0,0,0,0,0,-1,0]),
  ([0,0,1,0,1,-1,0,0,0], [0,0,0,0,0,1,-1,0,1], [0,0,1,1,0,1,0,0,0]),
  ([0,0,-1,0,0,1,0,0,0], [0,0,0,0,0,1,0,0,1], [0,0,0,1,0,1,0,0,0]),
  ([0,0,0,0,1,-1,0,0,0], [0,0,0,0,0,0,1,0,-1], [0,0,1,0,0,1,0,0,0]),
  ([0,1,0,0,0,0,0,0,0], [0,0,0,1,0,0,0,0,0], [1,0,0,0,0,0,0,0,0]),
  ([0,0,0,0,0,1,0,0,0], [0,0,0,0,0,0,0,1,0], [0,0,0,0,1,0,0,0,0]),
  ([0,0,0,1,0,0,0,0,0], [0,0,1,0,0,0,0,0,0], [0,0,0,0,0,1,0,0,0]),
  ([0,0,0,0,0,0,1,0,0], [0,1,0,0,0,0,0,0,0], [0,0,0,0,0,0,0,1,0]),
  ([0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,1])
]

def entry (terms : List Term) (p q s : Fin 9) : Int :=
  terms.foldl (fun z t => z + (t.1.getD p.val 0) *
     (t.2.1.getD q.val 0) * (t.2.2.getD s.val 0)) 0

def target (p q s : Fin 9) : Int :=
  if p.val % 3 = q.val / 3 ∧ p.val / 3 = s.val / 3 ∧
     q.val % 3 = s.val % 3 then 1 else 0

theorem productCount : laderman.length = 23 := by decide

theorem factorLengths :
    laderman.all (fun t => t.1.length == 9 && t.2.1.length == 9 && t.2.2.length == 9)
      = true := by decide

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem ladermanEntries : ∀ p q s : Fin 9, entry laderman p q s = target p q s := by
  decide

-- Replace M23 = A33 B33 by 2 A33 B33.
def perturbed : List Term :=
  laderman.set 22 ([0,0,0,0,0,0,0,0,2], [0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,1])

theorem negativeControl : ∀ p q s : Fin 9,
    entry perturbed p q s = target p q s +
      (if p.val = 8 ∧ q.val = 8 ∧ s.val = 8 then 1 else 0) := by
  decide

#print axioms productCount
#print axioms factorLengths
#print axioms ladermanEntries
#print axioms negativeControl
end MatMul3
