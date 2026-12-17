/- A self-contained Lean 4 proof of the one-sided rounded Gram pivot.
   For a test vector x on the remaining coordinates put z = <q,x>
   for the integer quotients q_i, and store pairs (d*q_i - c_i, d*x_i).
   Here c_i is the corresponding entry of the column being eliminated. -/
namespace Pivot

theorem square (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem combine (u v x y : Int) : (u*x)*(v*y) = (u*v)*(x*y) := by
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem one (z e y : Int) (h : 30*(e*e) ≤ 1000000000000000000) :
    60*(z*(e*y)) ≤ 1000000000*(z*z) + 30000000000*(y*y) := by
  have t := square (1000000000*z - 30*(e*y))
  have m := Int.mul_le_mul_of_nonneg_right h (square y)
  simp only [Int.sub_mul,Int.mul_sub] at t
  rw [combine 1000000000 1000000000 z z,
    combine 30 1000000000 (e*y) z, combine 1000000000 30 z (e*y),
    combine 30 30 (e*y) (e*y), Int.mul_comm (e*y) z, combine e e y y] at t
  rw [Int.mul_assoc 30] at m
  change (0:Int) ≤ 1000000000000000000*(z*z) - 30000000000*(z*(e*y)) - (30000000000*(z*(e*y))-900*((e*e)*(y*y))) at t
  omega

def dot : List (Int × Int) → Int
  | [] => 0
  | (e,y) :: t => e*y + dot t

def energy : List (Int × Int) → Int
  | [] => 0
  | (_,y) :: t => y*y + energy t

theorem many (z : Int) (l : List (Int × Int))
    (bounds : ∀ a ∈ l, 30*(a.1*a.1) ≤ 1000000000000000000) :
    60*(z*dot l) ≤ (l.length : Int)*(1000000000*(z*z)) + 30000000000*energy l := by
  induction l with
  | nil => simp [dot,energy]
  | cons a l ih =>
    rcases a with ⟨e,y⟩
    have h := one z e y (bounds (e,y) (by simp))
    have r := ih (fun u hu => bounds u (by simp [hu]))
    have c : (↑l.length.succ : Int) = ↑l.length + 1 := by omega
    simp only [List.length_cons,c,dot,energy,Int.mul_add,Int.add_mul,Int.one_mul]
    omega

/-- The old form is evaluated on (-z, d*x). The result gives the
    new form multiplied by d^2. The argument also covers pivot a=0. -/
theorem eliminate (z a D b : Int) (l : List (Int × Int))
    (n : l.length ≤ 30)
    (bounds : ∀ u ∈ l, 30*(u.1*u.1) ≤ 1000000000000000000)
    (den : a + 1000000000 ≤ D)
    (old : 0 ≤ a*(z*z) - 2*(D*(z*z)-z*dot l) + b) :
    0 ≤ b + 1000000000*energy l - D*(z*z) := by
  have k := many z l bounds
  have t := square z
  have r := Int.mul_le_mul_of_nonneg_right den t
  have v : (l.length : Int) ≤ 30 := by omega
  have s := Int.mul_le_mul_of_nonneg_right v (show (0:Int) ≤ 1000000000*(z*z) by omega)
  rw [Int.add_mul] at r
  omega

theorem remainder (e : Int) (lo : -120000000 ≤ e) (hi : e ≤ 120000000) :
    30*(e*e) ≤ 1000000000000000000 := by
  have t := Int.mul_nonneg (show 0 ≤ 120000000+e by omega) (show 0 ≤ 120000000-e by omega)
  simp only [Int.add_mul,Int.mul_sub,Int.mul_comm e 120000000] at t
  omega

#print axioms eliminate
#print axioms remainder
end Pivot
