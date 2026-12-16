import Network

/-! An edgewise separation example, using only the kernel for finite checks.
The graph and edge order are the ones in Section 1. -/
namespace Removable
namespace Cubic
variable {V E : Type} (G : Cubic V E)

def Matching (m : E → Bool) : Prop :=
  ∀ v, (m (G.a v)).toNat + (m (G.b v)).toNat + (m (G.c v)).toNat = 1

/-- Every edge outside m stays on one side, and the specified ends
are on opposite sides. Thus no path avoiding m joins them. -/
def Separated (m : E → Bool) (i : E) : Prop :=
  ∃ s : V → Bool, s (G.l i) ≠ s (G.r i) ∧
    ∀ j, s (G.l j) ≠ s (G.r j) → m j = true

end Cubic
namespace Example
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

abbrev V := Fin 12
abbrev E := Fin 18
def left : E → V := [0,0,0,1,2,1,2,3,5,3,6,4,5,8,9,6,7,9].get
def right : E → V := [1,2,3,4,4,5,6,7,7,8,8,9,10,10,10,11,11,11].get
def one : V → E := [0,0,1,2,3,5,6,7,9,11,12,15].get
def two : V → E := [1,3,4,7,4,8,10,8,10,14,13,16].get
def three : V → E := [2,5,6,9,11,12,15,16,13,17,14,17].get

def G : Cubic V E where
  l := left
  r := right
  a := one
  b := two
  c := three
  distinct := by unfold allDiff; decide +kernel
  loopless := by decide +kernel
  inc := by decide +kernel

open Hue
def initial : E → Hue := [red,green,blue,green,red,blue,blue,red,green,green,red,blue,red,blue,green,green,blue,red].get
def after : E → Bool × Bool :=
  [red.bits,red.bits,kz,green.bits,blue.bits,blue.bits,green.bits,red.bits,green.bits,red.bits,blue.bits,red.bits,red.bits,green.bits,blue.bits,red.bits,blue.bits,green.bits].get

theorem base : G.Tait initial := by
  unfold Cubic.Tait allDiff
  decide +kernel

theorem deleted : G.White 2 := by
  refine ⟨after, ?_, ?_⟩
  · unfold Cubic.Flow zeroAt
    decide +kernel
  · decide +kernel

def side0 : V → Bool := [true,true,true,false,true,true,false,false,false,true,true,false].get
def side1 : V → Bool := [true,true,true,false,true,false,true,false,false,true,false,true].get
def side2 : V → Bool := [true,true,true,false,true,false,false,false,false,false,false,false].get

theorem separated (m : E → Bool) (ok : G.Matching m) (mem : m 2 = true) :
    G.Separated m 2 := by
  have h0 : (m 0).toNat + (m 1).toNat + (m 2).toNat = 1 := ok 0
  have h1 : (m 0).toNat + (m 3).toNat + (m 5).toNat = 1 := ok 1
  have h2 : (m 1).toNat + (m 4).toNat + (m 6).toNat = 1 := ok 2
  have h3 : (m 2).toNat + (m 7).toNat + (m 9).toNat = 1 := ok 3
  have h4 : (m 3).toNat + (m 4).toNat + (m 11).toNat = 1 := ok 4
  have h5 : (m 5).toNat + (m 8).toNat + (m 12).toNat = 1 := ok 5
  have h6 : (m 6).toNat + (m 10).toNat + (m 15).toNat = 1 := ok 6
  have h7 : (m 7).toNat + (m 8).toNat + (m 16).toNat = 1 := ok 7
  have h8 : (m 9).toNat + (m 10).toNat + (m 13).toNat = 1 := ok 8
  have h9 : (m 11).toNat + (m 14).toNat + (m 17).toNat = 1 := ok 9
  have h10 : (m 12).toNat + (m 13).toNat + (m 14).toNat = 1 := ok 10
  have h11 : (m 15).toNat + (m 16).toNat + (m 17).toNat = 1 := ok 11
  have hit : ((m 2).toNat = 1 ∧ (m 6).toNat = 1 ∧ (m 8).toNat = 1 ∧ (m 13).toNat = 1 ∧ (m 17).toNat = 1) ∨
      ((m 2).toNat = 1 ∧ (m 5).toNat = 1 ∧ (m 10).toNat = 1 ∧ (m 14).toNat = 1 ∧ (m 16).toNat = 1) ∨
      ((m 2).toNat = 1 ∧ (m 5).toNat = 1 ∧ (m 6).toNat = 1 ∧ (m 11).toNat = 1) := by
    have t : (m 2).toNat = 1 := by rw [mem]; rfl
    by_cases x : (m 3).toNat = 1
    · left
      have a : (m 4).toNat = 0 := by omega
      have b : (m 10).toNat = 0 := by omega
      have c : (m 13).toNat = 1 := by omega
      have d : (m 12).toNat = 0 := by omega
      exact ⟨t, by omega, by omega, c, by omega⟩
    right
    have a : (m 3).toNat = 0 := by omega
    have b : (m 8).toNat = 0 := by omega
    have c : (m 16).toNat = 1 := by omega
    have d : (m 15).toNat = 0 := by omega
    by_cases y : (m 4).toNat = 1
    · left
      exact ⟨t, by omega, by omega, by omega, c⟩
    right
    exact ⟨t, by omega, by omega, by omega⟩
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have B : ∀ b : Bool, b.toNat = 1 → b = true := by decide
  rcases hit with e | e | e
  · refine ⟨side0, by decide +kernel, ?_⟩
    have cut : ∀ j, side0 (G.l j) ≠ side0 (G.r j) →
        j = 2 ∨ j = 6 ∨ j = 8 ∨ j = 13 ∨ j = 17 := by decide +kernel
    intro j hj
    rcases cut j hj with rfl|rfl|rfl|rfl|rfl <;>
      apply B <;> omega
  · refine ⟨side1, by decide +kernel, ?_⟩
    have cut : ∀ j, side1 (G.l j) ≠ side1 (G.r j) →
        j = 2 ∨ j = 5 ∨ j = 10 ∨ j = 14 ∨ j = 16 := by decide +kernel
    intro j hj
    rcases cut j hj with rfl|rfl|rfl|rfl|rfl <;>
      apply B <;> omega
  · refine ⟨side2, by decide +kernel, ?_⟩
    have cut : ∀ j, side2 (G.l j) ≠ side2 (G.r j) →
        j = 2 ∨ j = 5 ∨ j = 6 ∨ j = 11 := by decide +kernel
    intro j hj
    rcases cut j hj with rfl|rfl|rfl|rfl <;>
      apply B <;> omega

theorem edgewise :
    G.Tait initial ∧ G.White 2 ∧
    ∀ m : E → Bool, G.Matching m → m 2 = true → G.Separated m 2 :=
  ⟨base, deleted, separated⟩

#print axioms edgewise
end Example
end Removable
