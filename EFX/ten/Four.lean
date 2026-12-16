/- Four-way exchange on arbitrary finite masks. No ten-good bound.
   The utility rows are arbitrary monotone natural-valued functions.
   Only the separate threshold derivation needs additivity. -/
import Source
open Ten.Exchange
namespace Ten.Four

theorem sub_le {x y : Nat} (h : Under x y) : x ≤ y := by
  induction y using Nat.strongInductionOn generalizing x with
  | ind y ih =>
    by_cases hy : y = 0
    · subst y
      have hx := under_and.mp h
      simp at hx
      omega
    · have small : Under (x / 2) (y / 2) := by
        intro k hk
        simpa only [Nat.testBit_succ] using
          (h (k+1) (by simpa only [Nat.testBit_succ] using hk))
      have hi := ih (y / 2) (by omega) small
      have lo := h 0
      simp [Nat.testBit_zero] at lo
      omega

def Proper (x y : Nat) : Prop := Under x y ∧ x ≠ y

theorem Proper.lt {x y : Nat} (h : Proper x y) : x < y :=
  Nat.lt_of_le_of_ne (sub_le h.1) h.2

theorem Proper.into {x y z : Nat} (h : Proper x y) (j : Under y z) : Proper x z :=
  ⟨h.1.trans j,Nat.ne_of_lt (Nat.lt_of_lt_of_le h.lt (sub_le j))⟩

theorem proper_zero {x : Nat} (nx : x ≠ 0) : Proper 0 x :=
  ⟨fun g h => by simp at h,Ne.symm nx⟩

theorem best (P : Nat → Prop) (u : Nat → Nat) {M : Nat} (bound : ∀ x, P x → u x ≤ M)
    (has : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → u y ≤ u x := by
  obtain ⟨x,hx,h⟩ := Ten.Source.least P (fun x => M-u x) has
  refine ⟨x,hx,fun y hy => ?_⟩
  have l := bound x hx
  have j := bound y hy
  have q : M-u x ≤ M-u y := h y hy
  omega

structure Row where
  v : Nat → Nat
  zero : v 0 = 0
  mono : ∀ {x y}, Under x y → v x ≤ v y

instance : CoeFun Row (fun _ => Nat → Nat) where
  coe u := u.v

def Covers (u : Row) (own parcel : Nat) : Prop := ∀ k, Proper k parcel → u k ≤ u own

theorem Covers.sub {u : Row} {x y z} (h : Covers u x y) (k : Under z y) :
    Covers u x z := fun _ t => h _ (t.into k)

theorem Covers.inc {u : Row} {x y z} (h : Covers u x y) (k : u x ≤ u z) :
    Covers u z y := fun _ t => Nat.le_trans (h _ t) k

theorem covers_of {u : Row} {x y} (h : u y ≤ u x) : Covers u x y :=
  fun _ t => Nat.le_trans (u.mono t.1) h

def Atom (x : Nat) := x ≠ 0 ∧ ∀ k, Proper k x → k = 0

theorem Atom.safe {x : Nat} (h : Atom x) (u : Row) (own : Nat) : Covers u own x := by
  intro k hk
  rw [h.2 _ hk,u.zero]
  exact Nat.zero_le _

structure Split (w x y z : Nat) : Prop where
  wx : Apart w x
  wy : Apart w y
  wz : Apart w z
  xy : Apart x y
  xz : Apart x z
  yz : Apart y z

theorem Split.sub {w x y z a b c d : Nat} (h : Split w x y z)
    (hw : Under a w) (hx : Under b x) (hy : Under c y) (hz : Under d z) :
    Split a b c d :=
  ⟨h.wx.small hw hx,h.wy.small hw hy,h.wz.small hw hz,h.xy.small hx hy,
    h.xz.small hx hz,h.yz.small hy hz⟩

structure Fair (s a b p : Row) (w x y z : Nat) : Prop where
  split : Split w x y z
  sx : Covers s w x
  sy : Covers s w y
  sz : Covers s w z
  aw : Covers a x w
  ay : Covers a x y
  az : Covers a x z
  bw : Covers b y w
  bx : Covers b y x
  bz : Covers b y z
  pw : Covers p z w
  px : Covers p z x
  py : Covers p z y

def Low (s b p : Row) (z Xp q : Nat) : Prop := s q ≤ s z ∧ b q ≤ b z ∧ p q ≤ p Xp

def Menu (s b p : Row) (z Xp E q : Nat) : Prop :=
  Under q E ∧ ∀ k, Proper k q → Low s b p z Xp k

theorem Menu.down {s b p : Row} {z Xp E q r}
    (h : Menu s b p z Xp E q) (j : Under r q) : Menu s b p z Xp E r :=
  ⟨j.trans h.1,fun k t => h.2 k (t.into j)⟩

theorem menu_zero (s b p : Row) (z Xp E : Nat) : Menu s b p z Xp E 0 :=
  ⟨fun _ h => by simp at h,fun _ t => False.elim (Nat.not_lt_zero _ t.lt)⟩

theorem maximizer (s b p u : Row) (z Xp E : Nat) :
    ∃ q, Menu s b p z Xp E q ∧ ∀ k, Menu s b p z Xp E k → u k ≤ u q :=
  best (Menu s b p z Xp E) u.v (M := u E)
    (fun _ h => u.mono h.1) ⟨0,menu_zero s b p z Xp E⟩


/-- Local inputs. A is the parcel for s. D is the proposed transfer to a.
    It is enough to compare D to proper subsets of Xp. -/
structure Inputs (s a b p : Row) (z A E Xp D : Nat) : Prop where
  phys : Split z A E Xp
  single : Atom z
  sd : s D ≤ s z
  d : Under D E
  high : ∀ q, Proper q Xp → a q < a D
  gain : s z < s A
  sa : Covers s z A
  sx : Covers s z Xp
  ba : Covers b z A
  bx : Covers b z Xp
  pa : Covers p Xp A
  threshold : ∀ q, Proper q A → ∃ k, Menu s b p z Xp E k ∧ a q ≤ a k

def Outcome (s a b p : Row) (z A E Xp w x y t : Nat) : Prop :=
    Fair s a b p w x y t ∧ b z ≤ b y ∧
    ((w = A ∧ s z < s w) ∨
      (w = z ∧ b z < b y ∧ Proper t A ∧ p z < p t ∧
        (∀ q, Menu s b p z Xp E q → p q < p t) ∧
        (∀ q, Under q Xp → Atom q → p q < p t)))

theorem minimal {q : Nat} {P : Nat → Prop} (h : ∃ k, Under k q ∧ P k) :
    ∃ m, Under m q ∧ P m ∧ ∀ j, Proper j m → ¬P j := by
  obtain ⟨m,⟨hm,hp⟩,low⟩ := Ten.Source.least (fun k => Under k q ∧ P k) id h
  exact ⟨m,hm,hp,fun j hj hjp => Nat.not_le_of_lt hj.lt (low j ⟨hj.1.trans hm,hjp⟩)⟩

set_option maxHeartbeats 1200000 in
theorem exchange {s a b p : Row} {z A E Xp D : Nat} (i : Inputs s a b p z A E Xp D) :
    ∃ w x y t, Outcome s a b p z A E Xp w x y t := by
  obtain ⟨B,bB,maxB⟩ := maximizer s b p a z Xp E
  have aA : Covers a B A := by
    intro q hq
    obtain ⟨k,hk,le⟩ := i.threshold q hq
    exact Nat.le_trans le (maxB k hk)
  have nA : A ≠ 0 := by
    intro h
    have t := i.gain
    rw [h,s.zero] at t
    exact Nat.not_lt_zero _ t
  obtain ⟨t,ht,tA⟩ := best (fun k => Proper k A) p.v (M := p A)
    (fun k hk => p.mono hk.1) ⟨0,proper_zero nA⟩
  let fits := fun q => Under q Xp ∧ Covers a B q
  have h0 : fits 0 := ⟨fun _ h => by simp at h,
    fun _ h => False.elim (Nat.not_lt_zero _ h.lt)⟩
  obtain ⟨W,⟨wx,aw⟩,maxW⟩ := best fits p.v (M := p Xp)
    (fun _ h => p.mono h.1) ⟨0,h0⟩
  have gain := i.gain
  have gs := Nat.le_of_lt gain
  have phy := i.phys
  have flip : Split A E z Xp :=
    ⟨phy.xy,phy.wx.symm,phy.xz,phy.wy.symm,phy.yz,phy.wz⟩
  by_cases ok : p t ≤ p W ∧ Covers p W B
  · -- Give W to p and B to a.
    have sa : Covers s z B := fun _ h => (bB.2 _ h).1
    have ba : Covers b z B := fun _ h => (bB.2 _ h).2.1
    exact ⟨A,B,z,W,
      ⟨flip.sub (Under.refl A) bB.1 (Under.refl z) wx,sa.inc gs,i.single.safe _ _,
       (i.sx.sub wx).inc gs,aA,i.single.safe _ _,aw,i.ba,ba,i.bx.sub wx,
       fun _ h => Nat.le_trans (tA _ h) ok.1,ok.2,i.single.safe _ _⟩,
      Nat.le_refl _,.inl ⟨rfl,gain⟩⟩
  have fail : ¬Covers a B Xp := by
    intro h
    have le := maxW Xp ⟨Under.refl _,h⟩
    exact ok ⟨Nat.le_trans (i.pa _ ht) le,fun q hq => Nat.le_trans (bB.2 q hq).2.2 le⟩
  have obs : ∃ k, Under k Xp ∧ a B < a k := by
    apply Classical.byContradiction
    intro miss
    exact fail (fun k hk => Nat.le_of_not_lt (fun lt => miss ⟨k,hk.1,lt⟩))
  obtain ⟨G,gx,gainG,minG⟩ := minimal (P := fun k => a B < a k) obs
  have ag := Nat.le_of_lt gainG
  have pw : p G ≤ p W :=
    maxW G ⟨gx,fun j hj => Nat.le_of_not_lt (minG j hj)⟩
  have ga : Covers a G A := aA.inc ag
  have ax : ∀ q, Menu s b p z Xp E q → Covers a G q :=
    fun q hq => covers_of (Nat.le_trans (maxB q hq) ag)
  have turn : Split A Xp z E :=
    ⟨phy.xz,phy.wx.symm,phy.xy,phy.wz.symm,phy.yz.symm,phy.wy⟩
  obtain ⟨C,cC,maxC⟩ := maximizer s b p p z Xp E
  by_cases pass : p t ≤ p C
  · -- If C covers t it also covers W, by the failed first test.
    have wc : p W ≤ p C := by
      apply Nat.le_of_not_lt
      intro gt
      have le := Nat.le_of_lt gt
      exact ok ⟨Nat.le_trans pass le,covers_of (Nat.le_trans (maxC B bB) le)⟩
    have sc : Covers s z C := fun _ h => (cC.2 _ h).1
    have bc : Covers b z C := fun _ h => (cC.2 _ h).2.1
    exact ⟨A,G,z,C,
      ⟨turn.sub (Under.refl A) gx (Under.refl z) cC.1,(i.sx.sub gx).inc gs,
       i.single.safe _ _,sc.inc gs,ga,i.single.safe _ _,ax _ cC,i.ba,
       i.bx.sub gx,bc,fun _ h => Nat.le_trans (tA _ h) pass,
       covers_of (Nat.le_trans pw wc),i.single.safe _ _⟩,
      Nat.le_refl _,.inl ⟨rfl,gain⟩⟩
  have ct : p C < p t := Nat.lt_of_not_ge pass
  have wt : p W < p t := by
    apply Nat.lt_of_not_ge
    intro le
    exact ok ⟨le,covers_of (Nat.le_trans (maxC B bB) (Nat.le_trans (Nat.le_of_lt ct) le))⟩
  have miss : ¬Low s b p z Xp D := by
    intro ld
    have hd : Menu s b p z Xp E D :=
      ⟨i.d,fun _ h => ⟨Nat.le_trans (s.mono h.1) ld.1,
        Nat.le_trans (b.mono h.1) ld.2.1,Nat.le_trans (p.mono h.1) ld.2.2⟩⟩
    exact fail (fun q hq => Nat.le_trans (Nat.le_of_lt (i.high q hq)) (maxB D hd))
  obtain ⟨H,hd,outside,minH⟩ := minimal (P := fun k => ¬Low s b p z Xp k)
    (q := D) ⟨D,Under.refl D,miss⟩
  have hH : Menu s b p z Xp E H :=
    ⟨hd.trans i.d,fun k t => Classical.byContradiction (minH k t)⟩
  have sh := Nat.le_trans (s.mono hd) i.sd
  have ph : p H ≤ p t := Nat.le_trans (maxC H hH) (Nat.le_of_lt ct)
  have hg : b z < b H := Nat.lt_of_not_ge
    (fun le => outside ⟨sh,le,Nat.le_trans ph (i.pa _ ht)⟩)
  have bh := Nat.le_of_lt hg
  have bg := (i.bx.sub gx).inc bh
  have pg := Nat.le_trans pw (Nat.le_of_lt wt)
  by_cases top : p t ≤ p z
  · -- p takes the singleton good z, s takes the claim.
    have turn' : Split A Xp E z :=
      ⟨phy.xz,phy.xy,phy.wx.symm,phy.yz.symm,phy.wz.symm,phy.wy.symm⟩
    exact ⟨A,G,H,z,
      ⟨turn'.sub (Under.refl A) gx hH.1 (Under.refl z),(i.sx.sub gx).inc gs,
       covers_of (Nat.le_trans sh gs),i.single.safe _ _,ga,ax _ hH,i.single.safe _ _,
       i.ba.inc bh,bg,i.single.safe _ _,fun _ h => Nat.le_trans (tA _ h) top,
       covers_of (Nat.le_trans pg top),covers_of (Nat.le_trans ph top)⟩,
      bh,.inl ⟨rfl,gain⟩⟩
  · -- s keeps z. Agent b still improves.
    have turn' : Split z Xp E A :=
      ⟨phy.wz,phy.wy,phy.wx,phy.yz.symm,phy.xz.symm,phy.xy.symm⟩
    have st : Covers s z t := by
      -- s values t below its floor by the safety of the claim.
      exact i.sa.sub ht.1
    exact ⟨z,G,H,t,
      ⟨turn'.sub (Under.refl z) gx hH.1 ht.1,i.sx.sub gx,covers_of sh,st,
       i.single.safe _ _,ax _ hH,ga.sub ht.1,i.single.safe _ _,bg,
       (i.ba.sub ht.1).inc bh,i.single.safe _ _,covers_of pg,covers_of ph⟩,
      bh,.inr ⟨rfl,hg,ht,Nat.lt_of_not_ge top,
        fun q hq => Nat.lt_of_le_of_lt (maxC q hq) ct,
        fun q hq atom => Nat.lt_of_le_of_lt (maxW q ⟨hq,atom.safe _ _⟩) wt⟩⟩

#print axioms exchange

end Ten.Four
