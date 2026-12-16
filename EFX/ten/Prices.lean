/- Derivation of the local inequalities for the four-way exchange.
   This file never restricts a physical mask to ten bits. -/
import Four
open Ten.Exchange
namespace Ten.Four

theorem joined {x y z} (hx : Under x z) (hy : Under y z) : Under (x ||| y) z := by
  intro k hk
  rw [Nat.testBit_or,Bool.or_eq_true] at hk
  exact hk.elim (hx k) (hy k)

theorem pow_atom (n : Nat) : Atom (2^n) := by
  constructor
  · intro h
    have eq := congrArg (fun t : Nat => t.testBit n) h
    simp [powbit] at eq
  · intro k hk
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : k.testBit i = true
    · have eq : i = n := by simpa [powbit] using hk.1 i h
      subst i
      exact False.elim (Nat.not_le_of_lt hk.lt (sub_le ((bit_under _ _).mpr h)))
    · simp [h]

theorem missing {k x : Nat} (h : ¬ Under x k) :
    ∃ g, Atom g ∧ Under g x ∧ Apart g k := by
  apply Classical.byContradiction
  intro no
  apply h
  intro i hi
  by_cases he : k.testBit i = true
  · exact he
  · apply False.elim
    apply no
    refine ⟨2^i,pow_atom i,(bit_under _ _).mpr hi,?_⟩
    intro j hj hkj
    have eq : j = i := by simpa [powbit] using hj
    exact he (eq ▸ hkj)

theorem Atom.hit {x g : Nat} (hx : Atom x) (hg : Atom g) (h : Under g x) : x = g := by
  apply Classical.byContradiction
  intro ne
  exact hg.1 (hx.2 _ ⟨h,Ne.symm ne⟩)

theorem under_right {x y k : Nat} (sub : Under k (x ||| y))
    (away : Apart x k) : Under k y := by
  intro j h
  have q := sub j h
  rw [Nat.testBit_or,Bool.or_eq_true] at q
  exact q.resolve_left (fun t => away j t h)

theorem swap (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_or,Bool.or_comm]

theorem pair_part {x y k : Nat} (hx : Atom x) (hy : Atom y) (sub : Proper k (x ||| y)) :
    Under k x ∨ Under k y := by
  by_cases h : Under x k
  · have j : ¬Under y k := fun h' => Nat.not_le_of_lt sub.lt (sub_le (joined h h'))
    obtain ⟨g,hg,hgy,out⟩ := missing j
    rw [←hy.hit hg hgy] at out
    left
    exact under_right (by rw [swap]; exact sub.1) out
  · obtain ⟨g,hg,hgx,out⟩ := missing h
    rw [←hx.hit hg hgx] at out
    exact .inr (under_right sub.1 out)

theorem Low.sub {s b p : Row} {z Xp k x} (h : Low s b p z Xp x) (hk : Under k x) :
    Low s b p z Xp k :=
  ⟨Nat.le_trans (s.mono hk) h.1,Nat.le_trans (b.mono hk) h.2.1,
    Nat.le_trans (p.mono hk) h.2.2⟩

theorem Low.menu {s b p : Row} {z Xp E x} (h : Low s b p z Xp x) (he : Under x E) :
    Menu s b p z Xp E x := ⟨he,fun _ k => h.sub k.1⟩

def Additive (u : Row) : Prop := ∀ {x y}, Apart x y → u (x ||| y) = u x + u y

/-- Sufficient tests. R is retained at a, Q released at a, L retained at b.
    The second test follows from a singleton Q and the self-replacement test.
    The third follows for a two-good Q and singleton L in the same way. -/
def Price (a : Row) (f R Q L : Nat) : Prop :=
  Atom R ∨ (∀ g, Atom g → Under g R → a f ≤ a g) ∨
    (Atom L ∧ ∃ e, Atom e ∧ Under e Q ∧ ∀ g, Atom g → Under g R → a f ≤ a g + a e)

structure Cycle (s a b p : Row) (z R Q L f E Xp : Nat) : Prop where
  phys : Split z (R ||| f) E Xp
  frac : Apart R f
  diff : Apart Q L
  qe : Under Q E
  le : Under L E
  single : Atom z
  spare : Atom f
  addS : Additive s
  addA : Additive a
  loQ : Low s b p z Xp Q
  loL : Low s b p z Xp L
  source : s (R ||| Q) ≤ s z
  claimS : s z < s (R ||| f)
  noBack : s (L ||| f) ≤ s z
  claimA : a (R ||| Q) < a (L ||| f)
  noSelf : a (R ||| f) ≤ a (R ||| Q)
  sx : Covers s z Xp
  ax : Covers a (R ||| Q) Xp
  bx : Covers b z Xp
  sa : Covers s z (R ||| f)
  ba : Covers b z (R ||| f)
  pa : Covers p Xp (R ||| f)
  price : Price a f R Q L


set_option maxHeartbeats 1200000 in
theorem Cycle.local_inputs {s a b p : Row} {z R Q L f E Xp : Nat}
    (h : Cycle s a b p z R Q L f E Xp) :
    Inputs s a b p z (R ||| f) E Xp (Q ||| L) := by
  have rq := h.phys.xy.small (left_under R f) h.qe
  have lf := (h.phys.xy.small (right_under R f) h.le).symm
  have srq := h.addS rq
  have srf := h.addS h.frac
  have slf := h.addS lf
  have sql := h.addS h.diff
  have arq := h.addA rq
  have arf := h.addA h.frac
  have alf := h.addA lf
  have aql := h.addA h.diff
  have nS := h.source
  have cS := h.claimS
  have nL := h.noBack
  have nA := h.noSelf
  have cA := h.claimA
  have rlt : a R < a L := by omega
  have fq : a f ≤ a Q := by omega
  refine ⟨h.phys,h.single,by omega,joined h.qe h.le,?_,cS,h.sa,h.sx,h.ba,h.bx,h.pa,?_⟩
  · intro k hk
    have o := h.ax _ hk
    omega
  · intro k hk
    have rK : Under k R → ∃ q, Menu s b p z Xp E q ∧ a k ≤ a q :=
      fun j => ⟨L,h.loL.menu h.le,Nat.le_trans (a.mono j) (Nat.le_of_lt rlt)⟩
    by_cases hit : Under R k
    · have miss : ¬Under f k :=
        fun j => Nat.not_le_of_lt hk.lt (sub_le (joined hit j))
      obtain ⟨g,hg,gf,out⟩ := missing miss
      rw [←h.spare.hit hg gf] at out
      exact rK (under_right (by rw [swap]; exact hk.1) out)
    obtain ⟨g,hg,gr,out⟩ := missing hit
    have bound : a g + a k ≤ a (R ||| f) := by
      rw [←h.addA out]
      exact a.mono (joined (gr.trans (left_under _ _)) hk.1)
    rcases h.price with small|test|⟨hl,e,he,eq,test⟩
    · rw [←small.hit hg gr] at out
      exact ⟨Q,h.loQ.menu h.qe,Nat.le_trans (a.mono (under_right hk.1 out)) fq⟩
    · have lo := test g hg gr
      exact ⟨L,h.loL.menu h.le,by omega⟩
    · have lo := test g hg gr
      have edge := h.addA (h.diff.small eq (Under.refl L))
      refine ⟨e ||| L,⟨joined (eq.trans h.qe) h.le,?_⟩,by omega⟩
      intro i hi
      rcases pair_part he hl hi with j|j
      · exact h.loQ.sub (j.trans eq)
      · exact h.loL.sub j

theorem four_choices {s a b p : Row} {z R Q L f E Xp : Nat}
    (h : Cycle s a b p z R Q L f E Xp) :
    ∃ w x y t, Outcome s a b p z (R ||| f) E Xp w x y t := exchange h.local_inputs

#print axioms four_choices

end Ten.Four
