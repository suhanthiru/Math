/- Arithmetic steps used in the codegree gap argument.
   No graph, eigenvalue or enumeration oracle is assumed as a Lean axiom.
   The geometric hypotheses are explicit inputs to these implications. -/
namespace Support

theorem firstSupport (s r : Nat) (hr : 4 ≤ r)
    (norm : 44*r ≤ s*(s-2)+s%2) : 15 ≤ s := by
  by_cases h : s ≤ 14
  · have b := Nat.mul_le_mul h (show s-2 ≤ 12 from by omega)
    omega
  · omega

theorem light (s : Int) (projection : 45 ≤ 2*(s-1)) : 24 ≤ s := by
  omega

theorem double (d : Int) (overlap : 6 < 4+d)
    (prod : d ≤ 4) (nodiff : d ≠ 3) : d = 4 := by omega

theorem triple (W s a b c : Int) (weight : W ≤ 17) (size : s ≤ 32)
    (budget : 2*(a+b+c) ≤ 3+2*W-s)
    (dist : (22-2*a)+(22-2*b)+(22-2*c) ≤ 2*(s-3)+3) : False := by
  omega

theorem support33 (a b c : Int)
    (size : a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1) (sum : 2 ≤ a+b+c)
    (lights : 1 ≤ c → a ≤ 0 ∧ b ≤ 0) : a=1 ∧ b=1 := by
  omega

theorem forbiddenNine (r p q : Int) (rank : 2 ≤ r ∧ r ≤ 4)
    (ev : r%2=0 ∧ p%2=0 ∧ q%2=0) (signs : 0 ≤ p ∧ 0 ≤ q)
    (dim : p+q ≤ r) (mass : p+q = r → 36 ≤ 4*r)
    (spectral : 45*r-53*p-37*q ≤ 72) : False := by
  omega

theorem oneSided (r p q a b c T : Int)
    (parity : r%2=0 ∧ p%2=0 ∧ q%2=0)
    (bounds : a ≤ r ∧ p ≤ b ∧ q ≤ c)
    (enough : 45*r-53*p-37*q ≤ T) :
    45*(a+a%2)-53*(b-b%2)-37*(c-c%2) ≤ T := by
  omega

-- Every nonzero block product has size eight after retaining only the
-- relevant terms. Each double contributes to precisely one of the two
-- equations. The signs of the terms in these equations are unrestricted.
def splitOdd (x y : Int) : Prop := (x+y)%2=1
theorem cannotFill (a b c d e f : Int)
    (h₁ : splitOdd a d) (h₂ : splitOdd b e) (h₃ : splitOdd c f)
    (plus : (a+b+c)%2=0) (minus : (d+e+f)%2=0) : False := by
  unfold splitOdd at *
  omega

theorem blockCounts (pp pm z t : Int)
    (nonnegative : 0 ≤ pp ∧ 0 ≤ pm ∧ 0 ≤ z ∧ 0 ≤ t)
    (mate : 8*pp-8*pm=8) (size : pp+pm+z+t=7)
    (row : 1+8*pp+8*pm+4*t=45) :
    pp=3 ∧ pm=2 ∧ z=1 ∧ t=1 := by
  omega

def zeros : List Nat → Nat
  | [] => 0
  | x::l => x+zeros l

theorem cover (l : List Nat) (miss : ∀ x ∈ l, 0 < x) : l.length ≤ zeros l := by
  induction l with
  | nil => simp [zeros]
  | cons x xs ih =>
    have a := miss x (by simp)
    have b := ih (fun k h => miss k (by simp [h]))
    simp only [zeros, List.length_cons]
    omega

theorem noEightSquares (l : List Nat) (six : l.length=6)
    (each : ∀ x ∈ l, 0 < x) (four : zeros l ≤ 4) : False := by
  have h := cover l each
  omega

#print axioms firstSupport
#print axioms triple
#print axioms forbiddenNine
#print axioms oneSided
#print axioms cannotFill
#print axioms blockCounts
#print axioms noEightSquares
end Support
