import Std
/-!
Local lower bound for a prescribed distribution on a star.
Use the notation in the section "A limitation of one-cut extension".
The lift from graphs to parity and support counts is in the manuscript.
-/
namespace Boundary

/-- f is one in the second exterior pattern. g is the common bit
at Y1 and R0. x,y,w are the three *even* indicators. The other
arguments are the parities of a,b,c,d. -/
def atStar (a b c d x y w f g : Bool) : Prop :=
  (a ^^ c ^^ !x) = false ∧ (b ^^ d ^^ !x ^^ f) = false ∧
  (d ^^ !y ^^ g) = false ∧ (b ^^ !w ^^ g) = false ∧
  (f && g) = false

instance (a b c d x y w f g : Bool) : Decidable (atStar a b c d x y w f g) := by
  unfold atStar
  infer_instance

theorem parity :
    ∀ a b c d x y w f g : Bool, atStar a b c d x y w f g →
      let m := a.toNat + b.toNat + c.toNat + d.toNat
      let e := x.toNat + y.toNat + w.toNat
      m%2 = f.toNat ∧ (m+e)%2 = 1 ∧
      (f.toNat = 1 → e = 0 → 2 ≤ m) := by
  decide +kernel

/-- p indicates whether the edge of multiplicity k is present.
z counts the number of gaps. The inequalities with p come from
counting distinct edges of the connected support and, when some
path is odd, the existence of a cycle. -/
theorem row {m e f p z k h : Nat}
    (bit : f ≤ 1) (small : e ≤ 3) (gap : z ≤ e)
    (indi : p ≤ 1) (pres : p ≤ k)
    (odd : (m+e)%2=1) (b : m%2=f)
    (single : f=1 → e=0 → 2 ≤ m)
    (conn : z+1 ≤ m+p) (cycle : e<3 → z+2 ≤ m+p)
    (length : 6 ≤ h) :
    3 ≤ m+e ∧ 3*h + 2 + f + 2*z ≤ h*(m+e) + m + 2*k := by
  have low : 3 ≤ m+e := by omega
  refine ⟨low, ?_⟩
  have weight := Nat.mul_le_mul_left (m+e-3) length
  rw [Nat.mul_comm (m+e-3) h, Nat.mul_comm (m+e-3) 6, Nat.mul_sub, Nat.mul_sub] at weight
  have part : h*3 ≤ h*(m+e) := Nat.mul_le_mul_left h low
  omega

/-- m is the total count of the four smaller edges. The other
three edges are compulsory. All probabilities have common mass n. -/
theorem obstruction {n m x y w : Nat}
    (hn : 0 < n) (lower : 6*n ≤ m+x+y+w)
    (hs : 9*m ≤ 16*n)
    (px : 3*x ≤ 4*n) (py : 3*y ≤ 4*n) (pw : 3*w ≤ 4*n) :
    False := by omega

theorem breakPoint (h : Nat) : 26*h+16 < 27*h+10 ↔ 7 ≤ h := by omega

#print axioms parity
#print axioms row
#print axioms obstruction
#print axioms breakPoint
end Boundary
