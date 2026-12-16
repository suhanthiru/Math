import Std

/-!
Integer parts of the cyclic-cut argument in the half-integral note.
All weighted means below clear a positive mass W. One charge unit is
1/12 of a component, and targets are written in tenths of a charge unit.
The graph-theoretic hypotheses are inputs, not theorems of this file.
-/
namespace Cyclic

theorem exclusive (left right shared : Nat)
    (x : left ≤ 4) (y : right ≤ 4) (j : shared ≤ 5) :
    left + right + shared < 14 := by omega

/-- A noncrossing family, one reserved label, two representatives per row. -/
theorem hall (outside loops nonloops reserved : Nat)
    (hr : reserved ≤ 1) (neigh : reserved = 0 ∨ loops + nonloops ≥ 4)
    (h : outside = 0 ∨ 3 * (outside + 1) ≤ outside + loops + nonloops + 1) :
    2 * (outside + reserved + loops) ≤ nonloops + 3 * loops := by omega

/-- 3/5 marks, with a union bound for at most one or three repair slots,
and joint probabilities in the cases of a tree and no tree. -/
theorem retention :
    2 * (2 * 3 * 5^3 - 3^4) ≥ 2 * 5^4 ∧
    3 * 5 * (2 * 3 * 5^3 - 3 * 3^4) ≥ 6 * 2 * 5^4 ∧
    4 * 2 * 3^2 ≤ 3 * 5^2 ∧
    4 * 5^2 * 3^2 ≤ 6^2 * 5^2 := by decide +kernel

theorem pair (W joint sep hit : Nat)
    (both : 4 * joint ≤ W) (mark : 3 * (joint + sep) = W)
    (uniform : 8 * hit = sep) : W ≤ 96 * hit := by omega

/-- Vertex of c=0 with no critical neighbor. -/
theorem plain (W two four deductions : Nat)
    (m : 6 * two = 5 * W) (p : 12 * four = W)
    (q : 96 * deductions ≥ 4 * W) :
    12 * two + four ≤ 10 * W + 2 * deductions := by omega

/-- A c=0 vertex next to critical vertices. z counts selected
    critical incidences in active outcomes, with total mass W.
    The bound f on charged degree-four events is needed for h=1,2. -/
theorem neighbors (W z avoid f : Nat) (h4 : 12 * f ≤ W)
    (h : (6 * z ≤ W ∧ 12 * avoid ≤ 5 * W) ∨
         (6 * z ≤ 2 * W ∧ 6 * avoid ≤ W)) :
    f + 12 * avoid + 18 * z ≤ 10 * W := by omega

theorem many (W z : Nat) :
    (6 * z ≤ 3 * W → 18 * z ≤ 10 * W) ∧
    (6 * z ≤ 4 * W → 12 * z ≤ 10 * W) := by omega

/-- The available extra charge at c=1 is one half. -/
theorem oneDesignated (W on off : Nat)
    (hon : 6 * on ≤ W) (hoff : 6 * off ≤ W) :
    8 * on + 18 * off ≤ 5 * W ∧
    (6 * (on + 2 * off) ≤ 2 * W → 8 * on + 24 * off ≤ 5 * W) := by omega

theorem oneNone (W x y empty : Nat) (mass : 12 * empty = W) :
    (2 * (x + empty) ≤ W → 12 * x ≤ 5 * W) ∧
    (6 * x ≤ W → 6 * y ≤ W → 18 * x + 12 * y ≤ 5 * W) := by omega

theorem oneBlocked (W x y z : Nat)
    (i : 6 * (x+y) ≤ W) (j : 6 * (x+z) ≤ W) (k : 12 * z ≤ W) :
    24 * x + 18 * (y+z) ≤ 5 * W := by omega

theorem terminalPair (W switches active : Nat)
    (h : (3 * switches = 2 * W ∧ 12 * active ≤ W) ∨
         (2 * switches = W ∧ 6 * active ≤ W)) :
    10 * switches + 24 * active ≤ 10 * W := by omega

theorem shares (j : Nat) (h : j ≤ 2) :
    12 ≤ 10 * j + 6 * (2 - j) := by omega

/-- Irregular Moore bound for girth 10 evaluated at x/y. -/
def exceeds (x y upper : Nat) : Prop :=
    upper * y^4 < 2 * (y^4 + x*y^3 + x^2*y^2 + x^3*y + x^4)

theorem table :
    exceeds 5 4 16 ∧ exceeds 23 17 19 ∧ exceeds 8 5 30 ∧
    exceeds 65 31 60 ∧ exceeds 155 61 133 := by
  unfold exceeds
  decide +kernel

/-- A selected component with u vertices of degree two and w
of degree four. Input moore is the irregular Moore implication
for rational lower bounds on the average degree minus one. -/
theorem payment (u w deductions : Nat)
    (cycle : w = 0 → u ≥ 10)
    (figureEight : w = 1 → u ≥ 18)
    (adj : deductions ≤ 2*u) (adj' : deductions ≤ 4*w)
    (moore : ∀ x y b : Nat, 0 < y →
      x * (u+w) ≤ y * (u+3*w) → exceeds x y b → b < u+w) :
    120 + 2 * deductions ≤ 12 * u + w := by
  by_cases h : u ≥ 15 ∨ w ≥ 120 ∨ w ≤ 1
  · omega
  have a := moore 5 4 16 (by decide) (by omega) table.1
  have b := moore 23 17 19 (by decide) (by omega) table.2.1
  have c := moore 8 5 30 (by decide) (by omega) table.2.2.1
  have d := moore 65 31 60 (by decide) (by omega) table.2.2.2.1
  have e := moore 155 61 133 (by decide) (by omega) table.2.2.2.2
  omega

/-- The four lost half-unit allowances, possible lost deductions,
    transfers, and the price of charging a reserved parent.
    Units in this statement have been multiplied by 480. -/
theorem rootedBudget (contacts ports : Nat) (h : contacts + ports = 4) :
    576 + 289 * contacts ≤ 1920 ∧
    3840 + 480 * ports ≤ 5760 := by omega

theorem rootedForest (contacts ports boundary : Nat) (h : contacts + ports = 4)
    (cut : 2 * (1 + contacts) + 2 ≤ boundary + ports) :
    3 * contacts ≤ boundary := by omega

#print axioms hall
#print axioms retention
#print axioms plain
#print axioms oneBlocked
#print axioms payment
#print axioms rootedBudget
#print axioms rootedForest
end Cyclic
