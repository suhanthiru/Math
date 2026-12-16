import Std
/- Binary linear and affine calculations used in the covers argument.
   The arcs and the choice of a basis are geometric input. -/
namespace Covers

abbrev Vec := Bool × Bool
abbrev Char4 := Vec × Vec

def add (u v : Vec) : Vec := (u.1 ^^ v.1, u.2 ^^ v.2)
def flip (u : Vec) : Vec := (u.2,u.1)
def dot (u v : Vec) := (u.1 && v.1) ^^ (u.2 && v.2)
def eval (c z : Char4) := dot c.1 z.1 ^^ dot c.2 z.2
def zero : Vec := (false,false)
def e : Vec := (true,false)
def f : Vec := (false,true)
def both : Vec := (true,true)

def alt (s : Bool) : Nat → Bool
  | 0 => s
  | n+1 => !(alt s n)

theorem ends (s : Bool) (n : Nat) :
    (s ^^ alt s n) = decide (n%2 = 1) := by
  induction n with
  | zero => cases s <;> decide
  | succ n ih =>
    have eq : decide ((n+1)%2 = 1) = !(decide (n%2 = 1)) := by
      by_cases h : n%2 = 1
      · have k : (n+1)%2 ≠ 1 := by omega
        simp [h,k]
      · have k : (n+1)%2 = 1 := by omega
        simp [h,k]
    rw [eq, ← ih, alt]
    cases s <;> cases alt _ n <;> decide

/-- The active positions are listed in rim order, with the common
    singleton omitted. Each column is the parity of one opposite pair. -/
def parities (a b c d : Bool) : Vec := (a ^^ c,b ^^ d)

theorem seams :
    add (parities false false false false) (parities false false true true) = both ∧
    add (parities true false false false) (parities false true false false) = both :=
  by decide +kernel

def permits (c : Char4) := eval c (e,e) && eval c (f,f)
def chars : List Char4 :=
  [zero,e,f,both].flatMap fun x => [zero,e,f,both].map fun y => (x,y)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
theorem characters :
    (∀ a b c d, ((a,b),(c,d)) ∈ chars) ∧
    chars.filter permits = [(zero,both),(e,f),(f,e),(both,zero)] ∧
    chars.length = 16 ∧ chars.Nodup := by decide +kernel

/-- A loop with sheet change zero and intersection with the whole
    factor equal to one. It can be taken to be one of the four basis loops. -/
theorem translation : ∀ a b c d,
    permits ((a,b),(c,d)) = true →
    [(e,zero),(f,zero),(zero,e),(zero,f)].any (fun z =>
      !(eval ((a,b),(c,d)) z) && eval (both,both) z) = true := by
  decide +kernel

/-- Affine action on the four labels. -/
abbrev Aff := Bool × Vec
def lin (s : Bool) (x : Vec) := if s then flip x else x
def act (g : Aff) (x : Vec) := add (lin g.1 x) g.2
def mul (g h : Aff) : Aff := (g.1 ^^ h.1, act g h.2)
def id : Aff := (false,zero)
def r : Aff := (true,e)
def s : Aff := (true,zero)
def turns := [id,r,mul r r,mul r (mul r r)]
def all := turns ++ turns.map (mul s)

theorem action : ∀ i a b j c d x y,
    act (mul (i,a,b) (j,c,d)) (x,y) = act (i,a,b) (act (j,c,d) (x,y)) := by
  decide +kernel

theorem dihedral :
    (∀ i a b, (i,a,b) ∈ all) ∧ all.length = 8 ∧ all.Nodup ∧
    mul s s = id ∧ mul (mul r r) (mul r r) = id ∧
    mul s (mul r s) = mul r (mul r r) := by decide +kernel

theorem span : ∀ a b, dot both (a,b) = true →
    [(a,b),flip (a,b),zero,add (a,b) (flip (a,b))].Nodup := by
  decide +kernel

/-- Columns u,v project to one under the functional with kernel {0,3}.
    Their determinant changes on switching along the first path. -/
def det (u v : Vec) := (u.1 && v.2) ^^ (u.2 && v.1)
theorem rank : ∀ a b c d, dot both (a,b) = true → dot both (c,d) = true →
    det (add (a,b) both) (c,d) = !(det (a,b) (c,d)) ∧
    (det (a,b) (c,d) = false ↔ (a,b) = (c,d)) := by decide +kernel

#print axioms ends
#print axioms seams
#print axioms characters
#print axioms translation
#print axioms action
#print axioms dihedral
#print axioms span
#print axioms rank
end Covers
