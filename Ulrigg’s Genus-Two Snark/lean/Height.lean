import Std

/- Directed paths weighted by positive height increments.
   This file starts AFTER the surface arguments. It treats path costs,
   including coincident vertices, and the local arithmetic of the changes.
   No assertion here constructs the annulus or bounds its path integrals. -/
namespace Height

variable {V : Type} {r : V → V → Nat → Prop}

structure Routes (r : V → V → Nat → Prop) : Prop where
  stop (x) : r x x 0
  join : ∀ {x y z i j}, r x y i → r y z j → r x z (i+j)
  cycle : ∀ {x i}, r x x i → i = 0
  zero : ∀ {x y}, r x y 0 → x = y

def reaches (r : V → V → Nat → Prop) (x y : V) : Prop := ∃ i, r x y i
def ideal (r : V → V → Nat → Prop) (S : V → Prop) : Prop :=
  ∀ {x y i}, r x y i → S y → S x

def first (r : V → V → Nat → Prop) (x y z : V) : V → Prop :=
  fun v => reaches r v x ∨ reaches r v y ∨ reaches r v z

theorem closed (R : Routes r) (x y z : V) : ideal r (first r x y z) := by
  intro a b i h f
  rcases f with ⟨j,p⟩|⟨j,p⟩|⟨j,p⟩
  · exact .inl ⟨i+j,R.join h p⟩
  · exact .inr (.inl ⟨i+j,R.join h p⟩)
  · exact .inr (.inr ⟨i+j,R.join h p⟩)

theorem back (R : Routes r) {a b : V} {i n : Nat}
    (p : r a b i) (q : r b a n) (hi : 0 < i) : False := by
  have eq := R.cycle (R.join p q)
  omega

/-- The two threshold choices in the three-step case. Assumptions on
    directed paths are exactly the costs of the indicated lines,
    the bounds after concatenation, and the two internal copy bounds. -/
theorem choose (R : Routes r)
    (A0 A1 A2 A3 B0 B1 B2 B3 b c : V)
    (a01 : r A0 A1 1) (a12 : r A1 A2 1) (a23 : r A2 A3 1)
    (b32 : r B3 B2 1) (b21 : r B2 B1 1) (b10 : r B1 B0 1)
    (bc : r B3 c 2) (cb : r c b 2) (bb : r b B0 1)
    (along : ∀ {i}, r B3 B0 i → i ≤ 5)
    (alpha : ∀ {i}, r A0 B0 i → i ≤ 4)
    (beta : ∀ {i}, r B3 A3 i → i ≤ 4)
    (jump1 : ∀ {i}, r B1 A1 i → 4 ≤ i)
    (jump2 : ∀ {i}, r A2 B2 i → 4 ≤ i)
    (jump3 : ∀ {i}, r A1 B1 i → 4 ≤ i) :
    (∃ J, ideal r J ∧ J A1 ∧ J B2 ∧ J c ∧ ¬J A2 ∧ ¬J B1 ∧ ¬J b) ∨
    (∃ J, ideal r J ∧ J A0 ∧ J B1 ∧ J c ∧ ¬J A1 ∧ ¬J B0 ∧ ¬J b) := by
  have a02 := R.join a01 a12
  have a13 := R.join a12 a23
  have b31 := R.join b32 b21
  have b20 := R.join b21 b10
  have c0 := R.join cb bb
  have b3 := R.join bc cb
  have ba : ¬reaches r b A1 := by
    rintro ⟨i,h⟩
    have := beta (R.join (R.join b3 h) a13)
    omega
  have ba0 : ¬reaches r b A0 := by
    rintro ⟨i,h⟩
    exact ba ⟨_,R.join h a01⟩
  have ban : ¬reaches r b B2 := by
    rintro ⟨i,h⟩
    have := along (R.join (R.join b3 h) b20)
    omega
  have row : ¬reaches r b c := by
    rintro ⟨i,h⟩
    exact back R cb h (by decide)
  by_cases he : B1 = c
  · right
    let J := first r A0 B1 c
    refine ⟨J, closed R _ _ _, .inl ⟨_,R.stop _⟩,
      .inr (.inl ⟨_,R.stop _⟩), .inr (.inr ⟨_,R.stop _⟩),?_,?_,?_⟩
    · have f : ¬reaches r A1 B1 := by
        rintro ⟨i,h⟩
        have := alpha (R.join (R.join a01 h) b10)
        have := jump3 h
        omega
      rintro (⟨i,h⟩|h|h)
      · exact back R a01 h (by decide)
      · exact f h
      · exact f (he.symm ▸ h)
    · rintro (⟨i,h⟩|⟨i,h⟩|⟨i,h⟩)
      · exact ba0 ⟨_,R.join bb h⟩
      · exact back R b10 h (by decide)
      · exact back R c0 h (by decide)
    · rintro (h|h|h)
      · exact ba0 h
      · exact row (he ▸ h)
      · exact row h
  · left
    let J := first r A1 B2 c
    refine ⟨J,closed R _ _ _,.inl ⟨_,R.stop _⟩,
      .inr (.inl ⟨_,R.stop _⟩),.inr (.inr ⟨_,R.stop _⟩),?_,?_,?_⟩
    · rintro (⟨i,h⟩|⟨i,h⟩|⟨i,h⟩)
      · exact back R a12 h (by decide)
      · have := alpha (R.join (R.join a02 h) b20)
        have := jump2 h
        omega
      · have := alpha (R.join (R.join a02 h) c0)
        omega
    · rintro (⟨i,h⟩|⟨i,h⟩|⟨i,h⟩)
      · have := beta (R.join (R.join b31 h) a13)
        have := jump1 h
        omega
      · exact back R b21 h (by decide)
      · have := along (R.join (R.join b31 h) c0)
        have hi : i=0 := by omega
        subst i
        exact he (R.zero h)
    · rintro (h|h|h)
      · exact ba h
      · exact ban h
      · exact row h

/-- A predecessor change of three never spoils a permitted step. -/
theorem step (J : V → Prop) [DecidablePred J] (h : ideal r J)
    (x y : V) (n : Nat) (q : r x y n) (hn : n=1 ∨ n=2) :
    let t : Int := (n : Int) + (if J y then 3 else 0) - (if J x then 3 else 0)
    t=1 ∨ t=2 ∨ t= -1 ∨ t= -2 := by
  have hxy := h q
  by_cases a : J x <;> by_cases b : J y <;> simp [a,b] <;>
    first | omega | exact False.elim (a (hxy b))

theorem gray_add :
    let g : Nat → Nat := fun i => ([0,1,3,2] : List Nat)[i%4]!
    (∀ i j : Fin 4, (g (i.val+2) ^^^ g (j.val+2)) = (g i.val ^^^ g j.val)) ∧
    (∀ i j : Fin 4, ∀ t : Fin 2,
      (g (5+2*t.val-i.val) ^^^ g (5+2*t.val-j.val)) = (g i.val ^^^ g j.val)) := by
  decide +kernel

#print axioms choose
#print axioms step
#print axioms gray_add
end Height

namespace Height
variable {V : Type} {r : V → V → Nat → Prop}

def change (r : V → V → Nat → Prop) (a b c d e f : V) : Prop :=
  ∃ J, ideal r J ∧ J a ∧ J b ∧ J c ∧ ¬J d ∧ ¬J e ∧ ¬J f

/-- Failure of any one of the three thresholds has a short witness. -/
theorem blocked (R : Routes r) (A0 A3 B0 B3 q c a b d e : V) (j : Nat)
    (lo : 1 ≤ j) (hi : j ≤ 3)
    (a0 : r A0 a (j-1)) (ad : r a d 1) (d3 : r d A3 (3-j))
    (b3 : r B3 b (3-j)) (be : r b e 1) (e0 : r e B0 (j-1))
    (q3 : r B3 q 1) (qc : r q c 1) (c0 : r c B0 3)
    (along : ∀ {i}, r B3 B0 i → i ≤ 5)
    (alpha : ∀ {i}, r A0 B0 i → i ≤ 4)
    (beta : ∀ {i}, r B3 A3 i → i ≤ 4)
    (jumpD : ∀ {i}, r d b i → 4 ≤ i)
    (jumpA : ∀ {i}, r e a i → 4 ≤ i)
    (fail : ¬change r a b q d e c) :
    (j = 3 ∧ e = q) ∨ (∃ t, r c a t ∧ t+2 ≤ j) ∨ (∃ t, r c b t ∧ t+j ≤ 3) := by
  apply Classical.byContradiction
  intro bad
  apply fail
  refine ⟨first r a b q, closed R _ _ _,.inl ⟨_,R.stop _⟩,
    .inr (.inl ⟨_,R.stop _⟩),.inr (.inr ⟨_,R.stop _⟩),?_,?_,?_⟩
  · rintro (⟨t,h⟩|⟨t,h⟩|⟨t,h⟩)
    · exact back R ad h (by decide)
    · have := alpha (R.join (R.join (R.join a0 ad) h) (R.join be e0))
      have := jumpD h
      omega
    · have := alpha (R.join (R.join (R.join a0 ad) h) (R.join qc c0))
      omega
  · rintro (⟨t,h⟩|⟨t,h⟩|⟨t,h⟩)
    · have := beta (R.join (R.join (R.join b3 be) h) (R.join ad d3))
      have := jumpA h
      omega
    · exact back R be h (by decide)
    · have := along (R.join (R.join (R.join b3 be) h) (R.join qc c0))
      have eq : t=0 := by omega
      subst t
      exact bad (.inl ⟨by omega, R.zero h⟩)
  · rintro (⟨t,h⟩|⟨t,h⟩|⟨t,h⟩)
    · have := beta (R.join (R.join (R.join q3 qc) h) (R.join ad d3))
      exact bad (.inr (.inl ⟨t,h,by omega⟩))
    · have := along (R.join (R.join (R.join q3 qc) h) (R.join be e0))
      exact bad (.inr (.inr ⟨t,h,by omega⟩))
    · exact back R qc h (by decide)

/-- Distinct lifts of a cut point are at undirected distance at least
    three. Only the last two directed inequalities in this statement
    need this in addition to the crosscut bounds. -/
theorem chooseFive (R : Routes r)
    (A0 A1 A2 A3 B0 B1 B2 B3 q c : V)
    (a01 : r A0 A1 1) (a12 : r A1 A2 1) (a23 : r A2 A3 1)
    (b32 : r B3 B2 1) (b21 : r B2 B1 1) (b10 : r B1 B0 1)
    (q3 : r B3 q 1) (qc : r q c 1) (c0 : r c B0 3)
    (along : ∀ {i}, r B3 B0 i → i ≤ 5)
    (alpha : ∀ {i}, r A0 B0 i → i ≤ 4)
    (beta : ∀ {i}, r B3 A3 i → i ≤ 4)
    (jump : ∀ {i a b}, r a b i →
       ((a=A0 ∧ b=B0) ∨ (a=A1 ∧ b=B1) ∨ (a=A2 ∧ b=B2) ∨ (a=A3 ∧ b=B3) ∨
        (b=A0 ∧ a=B0) ∨ (b=A1 ∧ a=B1) ∨ (b=A2 ∧ a=B2) ∨ (b=A3 ∧ a=B3)) → 4 ≤ i)
    (two : ∀ {i j}, r c A2 i → r c B2 j → 3 ≤ i+j) :
    change r A0 B1 q A1 B0 c ∨ change r A1 B2 q A2 B1 c ∨ change r A2 B3 q A3 B2 c := by
  have b31 := R.join b32 b21
  have b20 := R.join b21 b10
  have a02 := R.join a01 a12
  have a13 := R.join a12 a23
  apply Classical.byContradiction
  intro bad
  have one := blocked R A0 A3 B0 B3 q c A0 B1 A1 B0 1 (by decide) (by decide)
    (R.stop _) a01 a13 b31 b10 (R.stop _) q3 qc c0 along alpha beta
    (fun h => jump h (by simp)) (fun h => jump h (by simp)) (fun h => bad (.inl h))
  have second := blocked R A0 A3 B0 B3 q c A1 B2 A2 B1 2 (by decide) (by decide)
    a01 a12 a23 b32 b21 b10 q3 qc c0 along alpha beta
    (fun h => jump h (by simp)) (fun h => jump h (by simp)) (fun h => bad (.inr (.inl h)))
  have third := blocked R A0 A3 B0 B3 q c A2 B3 A3 B2 3 (by decide) (by decide)
    a02 a23 (R.stop _) (R.stop _) b32 b20 q3 qc c0 along alpha beta
    (fun h => jump h (by simp)) (fun h => jump h (by simp)) (fun h => bad (.inr (.inr h)))
  rcases one with ⟨eq,_⟩|⟨t,_,_⟩|⟨t,h,hb⟩
  · omega
  · omega
  rcases second with ⟨eq,_⟩|⟨u,k,_⟩|⟨u,k,kb⟩
  · omega
  · have : u=0 := by omega
    subst u
    have ck := R.zero k
    have f : r A1 B1 t := ck ▸ h
    have := jump f (by simp)
    omega
  rcases third with ⟨_,eq⟩|⟨v,l,_⟩|⟨v,l,_⟩
  · have f : r c q u := eq ▸ k
    exact back R qc f (by decide)
  · have := two l k
    omega
  · exact back R (R.join q3 qc) l (by decide)

#print axioms chooseFive
end Height
