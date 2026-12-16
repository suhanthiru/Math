import Std

/-!
Integer-scaled inequalities for propagating one column in a weighted
strip. Total probability is 3*w and the gap reserved now has mass q,
so the deficit of odd rows is 2*q. For the pairing interpretation one
can refine the common denominator when halves or convex mixtures occur.
-/
namespace Adaptive

theorem pathBound {h p g w q : Nat}
    (len : 3 ≤ h) (outside : g ≤ w)
    (deficit : 2*q + p = 2*w) (avg : h*(2*q) ≤ 2*g) :
    3*q ≤ w ∧ (h-1)*q ≤ g-q ∧ p + 2*q = 2*w := by
  rw [Nat.mul_left_comm] at avg
  have lower := Nat.mul_le_mul_right q len
  have shift : h*q = (h-1)*q + q := by
    rw [← Nat.succ_mul]
    have : (h-1).succ = h := by omega
    rw [this]
  omega

/-- A group supply after subtracting its odd single rows. -/
theorem residual {u u' v c w q : Nat}
    (p : u + u' + 2*q = 2*w) (budget : u + v ≤ c)
    (test : u' + v + c ≥ 2*w) :
    c-u ≥ v ∧ c-u+v ≥ 2*q ∧ c-u ≥ q := by
  omega

/-- Split a row of mass r across two cells of capacities a,b. -/
theorem capacity {a b r x : Nat} (lo : r-b ≤ x) (hi : x ≤ min r a) :
    x ≤ a ∧ r-x ≤ b ∧ x+(r-x) = r := by omega

/-- The interval of attainable column sums meets both column bounds. -/
theorem choose {a b c d r s q : Nat} (rlo : q ≤ r) (slo : q ≤ s)
    (rhi : r ≤ a+b) (shi : s ≤ c+d) (f : q ≤ a+c) (g : q ≤ b+d) :
    ∃ x y : Nat,
      x ≤ a ∧ r-x ≤ b ∧ x+(r-x) = r ∧
      y ≤ c ∧ s-y ≤ d ∧ y+(s-y) = s ∧
      q ≤ x+y ∧ q ≤ (r-x)+(s-y) := by
  let z := max q ((r-b)+(s-d))
  have bounds : q ≤ z ∧ z ≤ r+s-q ∧
      (r-b)+(s-d) ≤ z ∧ z ≤ min r a + min s c := by
    unfold z
    omega
  let x := min (min r a) (z-(s-d))
  have hx : r-b ≤ x ∧ x ≤ min r a ∧ x ≤ z := by unfold x; omega
  have hy : s-d ≤ z-x ∧ z-x ≤ min s c := by unfold x; omega
  have cx := capacity hx.1 hx.2.1
  have cy := capacity hy.1 hy.2
  exact ⟨x,z-x,cx.1,cx.2.1,cx.2.2,cy.1,cy.2.1,cy.2.2,by omega,by omega⟩

/-- Opposite-cell pairs, followed by adjacent-cell pairs, attain both
mixed-pair maxima. These are the four cell counts after the diagonals. -/
def rem (a b c d : Nat) := (a-d, b-c, c-b, d-a)

theorem opposite (a b c d : Nat) :
    let (e,f,g,h) := rem a b c d
    let z := min a d + min b c
    z + min e g + min f h = min (a+b) (c+d) ∧
    z + min e f + min g h = min (a+c) (b+d) ∧
    min a d + min e g + min e f ≤ a ∧
    min b c + min f h + min e f ≤ b ∧
    min b c + min e g + min g h ≤ c ∧
    min a d + min f h + min g h ≤ d := by
  simp only [rem]
  omega

theorem withinRows {a b c d q : Nat}
    (r : 2*q ≤ a+b) (s : 2*q ≤ c+d) (col : q ≤ a+c) :
    2*q ≤ a+c + (min a b + min c d) := by
  omega

theorem room {v q w x r : Nat} (width : 3*q ≤ w)
    (need : v < 2*q) (row : 2*q ≤ r + v) (choice : x = min r (2*q)) :
    x + v + q ≤ w + 2*q ∧ 2*q ≤ v + x := by
  omega

theorem propagate {s t y q w : Nat} (total : s+t = 2*w+2*q)
    (pairs : 2*q ≤ min s t + y) :
    s ≤ 2*w+y ∧ t ≤ 2*w+y := by
  omega

/-- Both bits are those of state 1, with incoming and departing
incidences at opposite physical vertices. -/
def bit0 (even i : Bool) : Bool := if even then i else !i
def rung (even i j : Bool) : Nat := 1 + (i ^^ j ^^ even).toNat

theorem localParity :
    ∀ even i j : Bool,
      (i.toNat + (bit0 even j).toNat + rung even i j) % 2 = 0 ∧
      (j.toNat + (bit0 even i).toNat + rung even i j) % 2 = 0 := by
  decide +kernel

#print axioms pathBound
#print axioms residual
#print axioms capacity
#print axioms choose
#print axioms opposite
#print axioms withinRows
#print axioms room
#print axioms propagate
#print axioms localParity
end Adaptive
