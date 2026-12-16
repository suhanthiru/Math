import Mixed

/-!
Arithmetic of the two-path hitting argument. The clipped pair inequality
is homogeneous. The final cancellation takes its two lower and upper
cycle counts, the degree sums and stationarity at a positive minimum.
-/
namespace Tetrahedron.Cycles
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

/-- a,b are the out-masses. u,v are the two differences of out-neighbourhoods.
    x,y are the deficiencies. q is the larger of d,a,b. -/
theorem clip (d a b u v x y q : K)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u - v = a - b)
    (hx : (a ≤ d ∧ x = d - a) ∨ (d ≤ a ∧ x = 0))
    (hy : (b ≤ d ∧ y = d - b) ∨ (d ≤ b ∧ y = 0))
    (hq : d ≤ q ∧ a ≤ q ∧ b ≤ q ∧ (q = d ∨ q = a ∨ q = b)) :
    q * (x * u + y * v - x * y) ≤ d * u * v := by
  rcases hx with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hy with ⟨h3,h4⟩|⟨h3,h4⟩
  · have hq' : q = d := by grind
    have he : u - y = v - x := by grind
    have nn : 0 ≤ (u-y)*(v-x) := by
      rw [he]
      by_cases g : 0 ≤ v - x
      · exact OrderedRing.mul_nonneg g g
      · have k : 0 ≤ x - v := by grind
        have := OrderedRing.mul_nonneg k k
        grind
    apply OrderedAdd.sub_nonneg_iff.mp
    rw [hq',show d*u*v - d*(x*u+y*v-x*y) = d*((u-y)*(v-x)) by grind]
    exact OrderedRing.mul_nonneg hd nn
  · have hq' : q = b := by grind
    have r : 0 ≤ b - d := by grind
    have p := OrderedRing.mul_nonneg hd hu
    have m := OrderedRing.mul_nonneg ha r
    have z : 0 ≤ d * v - b * x := by
      have eq : d*v-b*x = d*u+a*(b-d) := by
        rw [h2,show v=u-a+b by grind]
        grind
      rw [eq]
      grind
    apply OrderedAdd.sub_nonneg_iff.mp
    rw [hq',h4,show d*u*v - b*(x*u+0*v-x*0) = u*(d*v-b*x) by grind]
    exact OrderedRing.mul_nonneg hu z
  · have hq' : q = a := by grind
    have r : 0 ≤ a - d := by grind
    have p := OrderedRing.mul_nonneg hd hv
    have m := OrderedRing.mul_nonneg hb r
    have z : 0 ≤ d * u - a * y := by
      have eq : d*u-a*y = d*v+b*(a-d) := by
        rw [h4,show u=v-b+a by grind]
        grind
      rw [eq]
      grind
    apply OrderedAdd.sub_nonneg_iff.mp
    rw [hq',h2,show d*u*v - a*(0*u+y*v-0*y) = v*(d*u-a*y) by grind]
    exact OrderedRing.mul_nonneg hv z
  · rw [h2,h4,show q*((0:K)*u+0*v-0*0) = 0 by grind]
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hd hu) hv

/-- Cancellation of the two excess terms after weighting by side. -/
theorem combine (m ca cb la lb ea eb ra rb ta tb pa pb : K)
    (loA : 2 * pa - la * la ≤ 2 * ca)
    (loB : 2 * pb - lb * lb ≤ 2 * cb)
    (hiA : ca ≤ m + rb) (hiB : cb ≤ m + ra)
    (pA : pa = la - ea - ta + rb)
    (pB : pb = lb - eb - tb + ra)
    (cross : ta + tb = la * lb) :
    2*(la+lb) - (la+lb)*(la+lb) ≤ 2*(ea+eb+2*m) := by
  grind

/-- Compactness and the boundary check reduce the hitting lemma to this step. -/
theorem minimum (f l : K) (hf : 0 < f)
    (stationary : 3*f = 2*l)
    (bounds : 2*l - l*l ≤ 2*f) :
    4 ≤ 9*f := by
  by_cases h : 4 ≤ 9*f
  · exact h
  · have hp : 0 < l := by grind
    have hq : 0 < 2-3*l := by grind
    have := OrderedRing.mul_pos hp hq
    grind

/-- Reduction from a two-path bound to the deficit for the large classes. -/
theorem deficit (f p r d : K) (hf : 4*d^3 ≤ 9*f)
    (hr : -(3*d^3) ≤ 4*r)
    (h : 3*f+r ≤ p) :
    7*d^3 ≤ 12*p := by grind

end Tetrahedron.Cycles
#print axioms Tetrahedron.Cycles.clip
#print axioms Tetrahedron.Cycles.combine
#print axioms Tetrahedron.Cycles.minimum
#print axioms Tetrahedron.Cycles.deficit
