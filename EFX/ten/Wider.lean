/- Two or more large parcels with a common priority prefix.
   "Large" means at least three goods, counting the free good. -/
import Seven
open Seven
namespace Wider

structure Size where
  t : Nat
  u : Nat
  d : Nat
  deriving DecidableEq

def split (n : Nat) (x : Size) : Prop :=
  2 ≤ x.t ∧ 2 ≤ x.u ∧ 1 ≤ x.d ∧ x.t+x.u+x.d = n

/-- If T_i and U_i are small enough, T_j must meet both. It must
also leave strictly fewer than d_j of D_i outside itself, since
otherwise T_j and a low subset of W_j cover both high sets. -/
def capacity (i j : Size) : Prop :=
  j.u < i.t ∨ j.u < i.u ∨ 2+i.d < j.t+j.d

theorem capacity_of_counts (i j : Size)
    (a b c : Nat) (partition : a+b+c = j.t)
    (ta : i.t ≤ j.u → 0 < a) (ub : i.u ≤ j.u → 0 < b)
    (overlap : i.d < c+j.d) : capacity i j := by
  unfold capacity
  omega

theorem large_pair {n : Nat} (bound : n ≤ 7)
    {i j : Size} (hi : split n i) (hj : split n j)
    (ij : capacity i j) (ji : capacity j i) (big : 3 ≤ j.u) :
    n = 7 ∧ j.u = 3 ∧ ((i.t = 4 ∧ i.u = 2 ∧ i.d = 1) ∨
                        (i.t = 3 ∧ i.u = 3 ∧ i.d = 1)) := by
  unfold split at hi hj
  unfold capacity at ij ji
  omega

variable {G : Type}

/-- Two high triple partitions cannot coexist with a third row that is high
on the complement of one point and low at both partitions. The extra point g
may be any good outside the two displayed triples, available on seven goods. -/
theorem two_triples (x y : Pattern G) (i j k : Row G) (d g : G)
    (hi : High i x) (hj : High j y) (hk : k.cap + k.cap < k.total - k.v d)
    (iy : Low i y) (jx : Low j x) (kx : Low k x) (ky : Low k y)
    (gx : ¬ x.has g) (gy : ¬ y.has g) : False := by
  have xd : ¬ x.has x.d := x.outside
  have yd : ¬ y.has y.d := y.outside
  have xys := crosses hi iy
  have yxs := crosses hj jx
  have dx : x.has d := by
    apply Classical.byContradiction
    intro h
    have a := kx.1
    have b := kx.2.1 d h
    omega
  have dy : y.has d := by
    apply Classical.byContradiction
    intro h
    have a := ky.1
    have b := ky.2.1 d h
    omega
  have xz : x.d ≠ d := fun e => xd (e.symm ▸ dx)
  have yz : y.d ≠ d := fun e => yd (e.symm ▸ dy)
  obtain ⟨a,na,ma,sa⟩ := remaining yxs dx yz
  obtain ⟨b,_nb,mb,sb⟩ := remaining xys dy xz
  have ha : a ≠ x.d := fun e => xd ((ma _).mpr (.inr (.inr e.symm)))
  have ab : a ≠ b := by
    intro e
    have h := hi.2
    have l := iy.2.1 _ yd
    rw [sa,e] at h
    rw [sb] at l
    omega
  have ay : ¬ y.has a := fun h =>
    ((mb a).mp h).elim ha (fun q => q.elim na.2 ab)
  have yg : y.d ≠ g := fun e => gx (e ▸ yxs)
  have ag : a ≠ g := fun e => gx ((ma _).mpr (.inr (.inr e.symm)))
  have low₁ := ky.2.2 y.d a g (Ne.symm na.1) yg ag yd ay gy
  have low₂ := kx.2.1 g gx
  rw [sa] at low₂
  omega

/-- The remaining implication is numerical. The two-triples lemma
supplies the excluded size combination in the third row. -/
theorem exceptional {n : Nat} (bound : n ≤ 7) {a b c : Size}
    (ha : split n a) (hb : split n b) (hc : split n c)
    (ab : capacity a b) (ba : capacity b a) (ac : capacity a c)
    (ca : capacity c a)
    (noAB : a.t = 3 → a.u = 3 → b.u = 3 → c.d = 1 → False)
    (noAC : a.t = 3 → a.u = 3 → c.u = 3 → b.d = 1 → False)
    (big : 3 ≤ a.u) :
    n = 7 ∧ a.u = 3 ∧ b.t = 4 ∧ b.u = 2 ∧ c.t = 4 ∧ c.u = 2 := by
  have bt := large_pair bound hb ha ba ab big
  have ct := large_pair bound hc ha ca ac big
  by_cases b3 : 3 ≤ b.u
  · have atB := large_pair bound ha hb ab ba b3
    exact False.elim (noAB (by omega) (by omega) (by omega) (by omega))
  by_cases c3 : 3 ≤ c.u
  · have atC := large_pair bound ha hc ac ca c3
    exact False.elim (noAC (by omega) (by omega) (by omega) (by omega))
  omega

#print axioms capacity_of_counts
#print axioms large_pair
#print axioms two_triples
#print axioms exceptional
end Wider
