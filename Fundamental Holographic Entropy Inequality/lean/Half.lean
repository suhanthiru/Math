/- Triangle masses in the four-star interval. aij is the mass at the
   pair ij in the group indexed by the smaller of the other two vertices.
   bij is the mass for the larger one. The first six inequalities express
   disjointness of the two groups at a pair. The remaining inequalities
   are the three pair sums at each of the four triples. -/
namespace Half
set_option maxHeartbeats 3000000

theorem saturated (k a01 b01 a02 b02 a03 b03 a12 b12 a13 b13 a23 b23 : Nat)
    (u01 : a01 + b01 ≤ k) (u02 : a02 + b02 ≤ k) (u03 : a03 + b03 ≤ k)
    (u12 : a12 + b12 ≤ k) (u13 : a13 + b13 ≤ k) (u23 : a23 + b23 ≤ k)
    (l30 : k ≤ b01 + b02) (l31 : k ≤ b01 + b12) (l32 : k ≤ b02 + b12)
    (l20 : k ≤ a01 + b03) (l21 : k ≤ a01 + b13) (l23 : k ≤ b03 + b13)
    (l10 : k ≤ a02 + a03) (l12 : k ≤ a02 + b23) (_l13 : k ≤ a03 + b23)
    (l01 : k ≤ a12 + a13) (l02 : k ≤ a12 + a23) (l03 : k ≤ a13 + a23) :
    2*a01=k ∧ 2*b01=k ∧ 2*a02=k ∧ 2*b02=k ∧ 2*a03=k ∧ 2*b03=k ∧
    2*a12=k ∧ 2*b12=k ∧ 2*a13=k ∧ 2*b13=k ∧ 2*a23=k ∧ 2*b23=k := by
  have h0 : b01+b02=k ∧ a01+b03=k ∧ a02+a03=k := by omega
  have h1 : b01+b12=k ∧ a01+b13=k ∧ a12+a13=k := by omega
  have h2 : b02+b12=k ∧ a02+b23=k ∧ a12+a23=k := by omega
  have h3 : b03+b13=k ∧ a03+b23=k ∧ a13+a23=k := by omega
  omega

theorem oddImpossible (s a : Nat) (h : 2*a = 2*s+1) : False := by omega
#print axioms saturated
#print axioms oddImpossible
end Half
