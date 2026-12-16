import Std
/-!
An inextendible prescribed star. The four edges with multiplicities
a,b,c,d meet X0 or X1. The three compulsory edges have multiplicities
x,y,w. Root incidences at X1,Y1,R0 have parities f,g,h. The incidence
at X0 is even, and is absent in the first exterior state.
-/
namespace Conditional

def admissible (a b c d f g h : Nat) : Prop :=
  (f=0 ∧ g=1 ∧ h=1 ∧ 0<a+b+c+d) ∨
  (f=1 ∧ g=0 ∧ h=0) ∨
  (f=0 ∧ g=0 ∧ h=0)

theorem charge {a b c d x y w f g h : Nat}
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (x0 : (a+c+x)%2=0) (x1 : (b+d+x+f)%2=0)
    (y1 : (d+y+g)%2=0) (r0 : (b+w+h)%2=0)
    (ext : admissible a b c d f g h) :
    6 ≤ a+b+c+d+x+y+w := by
  unfold admissible at ext
  omega

/-- Counts over n equal rows, after clearing probability denominators.
s counts the four lighter edges. -/
theorem obstruction {n s x y w : Nat}
    (hn : 0 < n) (low : 6*n ≤ s+x+y+w)
    (hs : 9*s ≤ 16*n)
    (px : 3*x ≤ 4*n) (py : 3*y ≤ 4*n) (pw : 3*w ≤ 4*n) :
    False := by omega

/-- In an even traversal of a path of length 12 all but at most one
of the edges must have multiplicity at least two. -/
theorem path12 {n e u : Nat} (copies : 12*(n-e)+22*e ≤ u) (cap : 3*u ≤ 48*n) :
    5*(n+e) ≤ 7*n := by omega

theorem expanded {n s x y w : Nat}
    (hn : 0 < n) (low : 6*n ≤ s+x+y+w)
    (hs : 9*s ≤ 16*n)
    (px : 5*x ≤ 7*n) (py : 5*y ≤ 7*n) (pw : 5*w ≤ 7*n) :
    False := by omega

#print axioms charge
#print axioms obstruction
#print axioms path12
#print axioms expanded
end Conditional
