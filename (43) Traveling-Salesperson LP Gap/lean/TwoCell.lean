import Std

/-!
The integer-scaled part of the two-cell lemma. Counts are natural
numbers. Rows and columns are oriented to have their smaller marginal
last, a,b,c,d are the supplies of 00,01,10,11. Among the n blocks,
r request row 1, s request column 1, f request both. Pair 00,11
and pair 10,01 each cover both. Every pair covers row 0 and column 0.
-/
namespace TwoCell

/-- k pairs cover both, l just row 1, m just column 1, z neither.
In addition to f joint requests, reserve u of k for row-only
requests and v for column-only requests. -/
def Fits (n a b c d r s f k l m z u v : Nat) : Prop :=
  d ≤ k ∧
  k + l + m + z = n ∧
  d + l + m + 2*z = a ∧
  k-d + m = b ∧ k-d + l = c ∧
  f + u + v ≤ k ∧
  u ≤ r-f ∧ v ≤ s-f ∧ r-f-u ≤ l ∧ s-f-v ≤ m

theorem allocation {n a b c d r s f : Nat}
    (total : a+b+c+d = 2*n) (row : c+d ≤ n) (col : b+d ≤ n)
    (joint : f ≤ r ∧ f ≤ s) (unionSize : r+s ≤ n+f)
    (hr : r ≤ c+d) (hs : s ≤ b+d) (unionBound : r+s ≤ b+c+d+f) :
    ∃ k l m z u v, Fits n a b c d r s f k l m z u v := by
  let x := c+d
  let y := b+d
  let k := max d (max (x+y-n) f)
  have hX : x = c+d := rfl
  have hY : y = b+d := rfl
  have interval : d ≤ k ∧ x+y ≤ n+k ∧ f ≤ k ∧
      k ≤ x ∧ k ≤ y ∧ k+r+s ≤ x+y+f := by
    unfold k
    omega
  refine ⟨k, x-k, y-k, n+k-(x+y), r-f-(x-k), s-f-(y-k), ?_⟩
  unfold Fits
  omega

theorem necessary {n a b c d r s f k l m z u v : Nat}
    (joint : f ≤ r ∧ f ≤ s)
    (ok : Fits n a b c d r s f k l m z u v) :
    r ≤ c+d ∧ s ≤ b+d ∧ r+s ≤ b+c+d+f ∧ r+s ≤ n+f := by
  unfold Fits at ok
  omega

theorem propagationTest {n a b c d r s f : Nat}
    (total : a+b+c+d = 2*n) (size : r+s ≤ n+f)
    (hr : r ≤ c+d) (hs : s ≤ b+d) (test : a > n → d = 0) :
    r+s ≤ b+c+d+f := by omega

/-- With four labels per unit and smaller margins last, only one
matrix can violate propagation. These are label counts, not doubled. -/
theorem four {a b c d : Nat} (total : a+b+c+d=4)
    (heavy : 2<a) (opposite : 0<d) :
    a=3 ∧ b=0 ∧ c=0 ∧ d=1 := by omega

#print axioms allocation
#print axioms necessary
#print axioms propagationTest
#print axioms four
end TwoCell
