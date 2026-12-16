import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Small-squares identity for sharp qutrit discrimination.
An element (a,b) stands for a + b ω, with ω² + ω + 1 = 0.
All ten real coordinates are arbitrary. No floating-point constants.
-/
noncomputable section
namespace CQC.Weyl
structure Pair (R : Type) where
  a : R
  b : R

section
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [Pow R Nat]
  [OfNat R 2] [OfNat R 3] [OfNat R 4] [OfNat R 5] [OfNat R 6] [OfNat R 7]
  [OfNat R 12] [OfNat R 13] [OfNat R 16] [OfNat R 24] [OfNat R 29] [OfNat R 53]

def plus (x y : Pair R) : Pair R := ⟨x.a + y.a,x.b + y.b⟩
def minus (x y : Pair R) : Pair R := ⟨x.a - y.a,x.b - y.b⟩
def times (x y : Pair R) : Pair R :=
  ⟨x.a*y.a - x.b*y.b, x.b*y.a + x.a*y.b - x.b*y.b⟩
def sc (s : R) (x : Pair R) : Pair R := ⟨s*x.a,s*x.b⟩
def bar (x : Pair R) : Pair R := ⟨x.a-x.b, -x.b⟩
def rot (x : Pair R) : Pair R := ⟨-x.b,x.a-x.b⟩
def invrot (x : Pair R) : Pair R := ⟨x.b-x.a,-x.a⟩
def nr (x : Pair R) := x.a^2 - x.a*x.b + x.b^2
def twice (x : Pair R) := 2*x.a-x.b

local infixl:65 " +ₑ " => plus
local infixl:65 " -ₑ " => minus
local infixl:70 " *ₑ " => times
local infixr:71 " •ₑ " => sc

def dot2 (x y : Pair R) := 2*(x.a*y.a+x.b*y.b) - x.a*y.b-x.b*y.a

def diag (a b c d : Pair R) :=
  let u := a +ₑ c
  let v := b +ₑ d
  5 * nr u + 13 * dot2 u v + 53 * nr v + nr (a -ₑ b -ₑ c +ₑ d)

def axis (a b c d : Pair R) :=
  nr (2 •ₑ (a -ₑ b) +ₑ 3 •ₑ (c +ₑ d)) + 29*nr (c -ₑ d)

def hol (a b c y : Pair R) (d : R) :=
  d •ₑ ((a *ₑ a) -ₑ 4 •ₑ (b *ₑ c)) +ₑ
  3 •ₑ (y *ₑ ((b *ₑ b) -ₑ 2 •ₑ (c *ₑ a))) -ₑ
  3 •ₑ (bar y *ₑ ((c *ₑ c) -ₑ 2 •ₑ (b *ₑ a)))

def blocks (x y p q h k : Pair R) (N : R) :=
  24 * (nr ((x *ₑ p) -ₑ bar (x *ₑ p)) + nr ((y *ₑ q) -ₑ bar (y *ₑ q))) +
  2 * axis (x *ₑ bar p) (N •ₑ bar x) (y *ₑ h) (bar y *ₑ k) +
  2 * axis (y *ₑ bar q) (N •ₑ bar y) (x *ₑ h) (bar x *ₑ bar k) +
  2 * diag (x *ₑ bar k) (bar x *ₑ q) (y *ₑ k) (bar y *ₑ p) +
  2 * diag (x *ₑ bar h) (bar x *ₑ bar q) (bar y *ₑ h) (y *ₑ p)

def tri (a b c x y : Pair R) :=
  let d := twice x
  let e := twice (rot x)
  let f := twice (invrot x)
  let u := (y *ₑ c) +ₑ (bar y *ₑ b)
  let v := (y *ₑ a) +ₑ (bar y *ₑ c)
  let w := (y *ₑ b) +ₑ (bar y *ₑ a)
  let N := nr a + nr b + nr c
  let A := d^2 + e^2 + f^2 + 6*nr y
  let B := d^2*nr a + e^2*nr b + f^2*nr c + nr u + nr v + nr w
  let m := d*nr a + e*nr b + f*nr c
  let n := twice (y *ₑ (bar a *ₑ c +ₑ bar b *ₑ a +ₑ bar c *ₑ b))
  let t := d*dot2 a u + e*dot2 b v + f*dot2 c w
  2*A*N^2+4*B*N-7*(m^2+n^2)+12*t*N-6*m*n

def squares (a b c x y : Pair R) :=
  let p : Pair R := ⟨nr a - nr c, nr b - nr c⟩
  let u := bar a *ₑ c
  let v := bar b *ₑ a
  let w := bar c *ₑ b
  let q := u +ₑ v +ₑ w
  let h := rot u +ₑ invrot v +ₑ w
  let k := invrot (bar v) +ₑ bar w +ₑ rot (bar u)
  let d := twice x
  let e := twice (rot x)
  let f := twice (invrot x)
  3 * blocks x y p q h k (nr a+nr b+nr c) +
  16 * (nr (hol a b c y (e-f)) + nr (hol b c a y (f-d)) + nr (hol c a b y (d-e)))


end
abbrev E := Pair ℝ
local infixl:65 " +ₑ " => plus
local infixl:65 " -ₑ " => minus
local infixl:70 " *ₑ " => times
local infixr:71 " •ₑ " => sc

theorem nr_pos (x : E) : 0 ≤ nr x := by
  unfold nr
  linarith only [sq_nonneg (2*x.a-x.b),sq_nonneg x.b]

theorem diag_pos (a b c d : E) : 0 ≤ diag a b c d := by
  have h (u v : E) :
      5 * (5 * nr u + 13 * dot2 u v + 53 * nr v) =
      nr (5 •ₑ u +ₑ 13 •ₑ v) + 96 * nr v := by
    unfold nr plus sc dot2
    dsimp
    ring
  have h' (u v : E) : 0 ≤ 5 * nr u + 13 * dot2 u v + 53 * nr v := by
    linarith only [h u v, nr_pos (5 •ₑ u +ₑ 13 •ₑ v), nr_pos v]
  exact add_nonneg (h' _ _) (nr_pos _)

theorem axis_pos (a b c d : E) : 0 ≤ axis a b c d :=
  add_nonneg (nr_pos _) (mul_nonneg (by norm_num) (nr_pos _))

theorem blocks_pos (x y p q h k : E) (N : ℝ) : 0 ≤ blocks x y p q h k N := by
  have dbl : (0:ℝ) ≤ 2 := by norm_num
  refine add_nonneg ?_ (mul_nonneg dbl (diag_pos _ _ _ _))
  refine add_nonneg ?_ (mul_nonneg dbl (diag_pos _ _ _ _))
  refine add_nonneg ?_ (mul_nonneg dbl (axis_pos _ _ _ _))
  refine add_nonneg ?_ (mul_nonneg dbl (axis_pos _ _ _ _))
  exact mul_nonneg (by norm_num : (0:ℝ) ≤ 24) (add_nonneg (nr_pos _) (nr_pos _))

theorem squares_pos (a b c x y : E) : 0 ≤ squares a b c x y := by
  exact add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (blocks_pos _ _ _ _ _ _ _))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16)
      (add_nonneg (add_nonneg (nr_pos _) (nr_pos _)) (nr_pos _)))

-- Proof by reflection. The same definitions are evaluated first on formal
-- expressions and then on reals. The substitutions below agree by reduction.
namespace Cert
open Lean.Grind.CommRing
local instance : Add Expr := ⟨Expr.add⟩
local instance : Neg Expr := ⟨Expr.neg⟩
local instance : Mul Expr := ⟨Expr.mul⟩
local instance : Sub Expr := ⟨Expr.sub⟩
local instance : Pow Expr Nat := ⟨Expr.pow⟩
local instance (n : Nat) : OfNat Expr n := ⟨Expr.num n⟩

def v (i : Nat) : Pair Expr := ⟨.var i,.var (i+1)⟩
def lhs : Expr := 48 * tri (v 0) (v 2) (v 4) (v 6) (v 8)
def rhs : Expr := squares (v 0) (v 2) (v 4) (v 6) (v 8)
def ctx (a b c x y : E) : Context ℝ :=
  .branch 4 (.branch 2 (.branch 1 (.leaf a.a) (.leaf a.b))
                       (.branch 3 (.leaf b.a) (.leaf b.b)))
            (.branch 6 (.branch 5 (.leaf c.a) (.leaf c.b))
               (.branch 8 (.branch 7 (.leaf x.a) (.leaf x.b))
                          (.branch 9 (.leaf y.a) (.leaf y.b))))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
theorem cert : (lhs.toPoly == rhs.toPoly) = true := by
  native_decide
end Cert

open Cert in
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem identity (a b c x y : E) :
    48 * tri a b c x y = squares a b c x y :=
  Lean.Grind.CommRing.Expr.eq_of_toPoly_eq (ctx a b c x y) lhs rhs cert

theorem sharp_form (a b c x y : E) : 0 ≤ tri a b c x y := by
  linarith only [identity a b c x y, squares_pos a b c x y]

end CQC.Weyl
end
#print axioms CQC.Weyl.sharp_form
