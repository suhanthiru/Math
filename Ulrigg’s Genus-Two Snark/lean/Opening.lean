import Std
/- Local substitutions for the reverse searches. Each external variable
   is fixed, even when some of them belong to the same edge. -/
namespace Opening

abbrev C := Fin 3

def rain (a b c : C) := a != b && b != c && c != a

def third (x y : C) : C :=
  ⟨(6 - x.val - y.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem forced : ∀ a b c : C,
    rain a b c = true ↔ a ≠ b ∧ third a b = c ∧
      ((a.val+1) ^^^ (b.val+1)) = c.val+1 := by decide +kernel

/-- Two triangles with fixed outer colors in cyclic order a,b,c,d
    and inward edge t. -/
def join (a b c d t : C) : Bool := rain a b t && rain c d t

abbrev ok (a b c d : C) : Prop := ∃ t, join a b c d t = true

/-- A and C. Opening a quadrilateral and flipping its diagonal give
    complementary possibilities for fixed outer colors. -/
theorem quadrangle : ∀ a b c d t, join a b c d t = true →
    (ok a c b d ↔ a ≠ c) ∧ (ok b c d a ↔ a = c) ∧
    (a = c ↔ b = d) := by decide +kernel

abbrev Word := C × C × C × C × C

def wheel (s t u v w : C) : Word :=
  (third s t, third t u, third u v, third v w, third w s)

def alone : Word → Bool
  | (a,b,c,d,e) => e != a && e != b && e != c && e != d

def shape : Word → Bool
  | (a,b,c,d,e) =>
    (rain a b e && b == c && c == d) || (rain d b e && a == b && b == c)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

/-- On a five-wheel every singleton at position 4 is accompanied by one
    at 0 or 3. The spokes must differ consecutively. -/
theorem singleton : ∀ s t u v w : C,
    s ≠ t → t ≠ u → u ≠ v → v ≠ w → w ≠ s →
    (alone (wheel s t u v w) = true ↔ shape (wheel s t u v w) = true) := by
  decide +kernel

/-- B. Five exterior edges cp, pu, ul, ld, dc. Replace the center
    with the seven vertices of the marked disk and check every row. -/
def insert : Word → Bool
  | (cp,pu,ul,ld,dc) =>
    let left := cp != pu
    let bu := if left then cp else dc
    let au := if left then dc else ld
    let ab := pu
    let bc := if left then pu else dc
    let da := if left then dc else pu
    let bp := third bu pu
    let al := third au ul
    let m := third ab dc
    rain bc cp bp && rain bp pu bu && rain ab bu au &&
    rain au ul al && rain al ld da && join ab dc bc da m

theorem marked : ∀ a b c d e,
    shape (a,b,c,d,e) = true → insert (a,b,c,d,e) = true := by
  decide +kernel

#print axioms forced
#print axioms quadrangle
#print axioms singleton
#print axioms marked
end Opening
