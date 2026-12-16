/- Run with Lean 4.4.0, no Mathlib. No native_decide.
   Rows stand for their values divided by sqrt 200. -/
import Init

structure Row where
  x : Int
  y : Int
  z : Int
  w : Int
  t : Int
deriving Repr

def dot (a b : Row) : Int :=
  a.x*b.x + a.y*b.y + a.z*b.z + a.w*b.w + a.t*b.t

def valid : List Row → Bool
  | [] => true
  | a::xs => dot a a == 200 && xs.all (fun b => dot a b ≤ 100) && valid xs

def Good (a : Row) : List Row → Prop
  | [] => True
  | b::xs => dot a b ≤ 100 ∧ Good a xs

theorem good_sound (a : Row) (l : List Row) (h : l.all (fun b => decide (dot a b ≤ 100)) = true) : Good a l := by
  induction l with
  | nil => exact True.intro
  | cons b l ih =>
    have h2 : (decide (dot a b ≤ 100) && l.all (fun c => decide (dot a c ≤ 100))) = true := h
    simp [Bool.and_eq_true] at h2
    exact ⟨h2.1, ih h2.2⟩

def Fits : List Row → Prop
  | [] => True
  | a::xs => dot a a = 200 ∧ Good a xs ∧ Fits xs

theorem valid_sound (l : List Row) (h : valid l = true) : Fits l := by
  induction l with
  | nil => exact True.intro
  | cons a l ih =>
    simp [valid, Bool.and_eq_true] at h
    exact ⟨h.1.1, good_sound a l h.1.2, ih h.2⟩

def axes (s t : Int) : List Row :=
  [⟨s,t,0,0,0⟩,⟨s,0,t,0,0⟩,⟨s,0,0,t,0⟩,⟨s,0,0,0,t⟩,
   ⟨0,s,t,0,0⟩,⟨0,s,0,t,0⟩,⟨0,s,0,0,t⟩,
   ⟨0,0,s,t,0⟩,⟨0,0,s,0,t⟩,⟨0,0,0,s,t⟩]

def D5 := axes 10 10 ++ axes 10 (-10) ++ axes (-10) 10 ++ axes (-10) (-10)

def cap (s : Int) : List Row :=
  [⟨-s,s,s,s,10⟩,⟨s,-s,s,s,10⟩,⟨s,s,-s,s,10⟩,⟨s,s,s,-s,10⟩]

def L5 := D5.filter (fun a => a.t != 10) ++ cap 5 ++ cap (-5)

def height (a : Row) := a.x + a.y + a.z + a.w + a.t

def swapLayer (l : List Row) :=
  l.filter (fun a => height a ≤ 0) ++
   (l.filter (fun a => height a == -20)).map
      (fun a => (⟨a.x+8,a.y+8,a.z+8,a.w+8,a.t+8⟩ : Row))

def Q5 := swapLayer D5
def R5 := swapLayer L5

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
theorem roots : D5.length = 40 ∧ Fits D5 := ⟨by decide, valid_sound _ (by decide)⟩
theorem leech : L5.length = 40 ∧ Fits L5 := ⟨by decide, valid_sound _ (by decide)⟩
theorem szollosi : Q5.length = 40 ∧ Fits Q5 := ⟨by decide, valid_sound _ (by decide)⟩
theorem cohnRajagopal : R5.length = 40 ∧ Fits R5 := ⟨by decide, valid_sound _ (by decide)⟩
#print axioms roots
#print axioms leech
#print axioms szollosi
#print axioms cohnRajagopal



