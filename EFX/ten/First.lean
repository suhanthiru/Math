/- Reserve mask 512 for one unassigned good. -/
import Transport
open Ten Ten.Semantics Ten.Exchange Ten.Source
namespace Ten.Rename

def swap (a b : Nat) (t : Nat) := if t = a then b else if t = b then a else t

theorem swap_ok {S : List Nat} {a b : Nat} (ha : a ∈ S) (hb : b ∈ S)
    (t : Nat) (ht : t ∈ S) : swap a b t ∈ S := by
  unfold swap; split
  · exact hb
  · split
    · exact ha
    · exact ht

theorem twice (a b t : Nat) : swap a b (swap a b t) = t := by
  by_cases e : a = b
  · subst b; by_cases h : t = a <;> simp [swap,h]
  by_cases h : t = a
  · simp [swap,h,e,Ne.symm e]
  by_cases j : t = b <;> simp [swap,h,j,e,Ne.symm e]

def transposition {S : List Nat} {a b : Nat} (ha : a ∈ S) (hb : b ∈ S) : Bij S :=
  ⟨swap a b,swap a b,swap_ok ha hb,swap_ok ha hb,fun _ _ => twice _ _ _,fun _ _ => twice _ _ _⟩

theorem low_iff {a : Nat} (ha : a < 1024) : a < 512 ↔ 512 ∉ items a := by
  constructor
  · intro lt mem
    exact Nat.not_le.mpr lt ((item_iff.mp mem).2.le ha)
  · intro notin
    apply Nat.lt_of_not_ge
    intro ge
    obtain ⟨k,hk,mem⟩ := Nat.ge_two_pow_implies_high_bit_true (show a ≥ 2^9 from ge)
    have lt : k < 10 := by
      apply Nat.lt_of_not_ge
      intro h
      exact Nat.not_le.mpr ha (Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1 < 2) h)
        (Nat.testBit_implies_ge mem))
    have ek : k = 9 := by omega
    subst k
    exact notin (item_iff.mpr ⟨by decide,(bit_under _ 9).mpr mem⟩)

theorem normalize {x : Allocation} {w : Weights} (h : Maximal w x N) :
    ∃ w' y, Maximal w' y N ∧ LastFree y := by
  obtain ⟨g,hg,notin⟩ := free_good h.valid (h.stop x h.valid h.old).1
  let p := transposition (by decide : 512 ∈ goods) hg
  let y := relabel (ident N) p x
  have val : legal y = true := valid _ _ h.valid
  have rel : Rel (ident N) p x y := rel_pull _ _ h.valid
  have hm := transport _ _ h val rel
  refine ⟨_,y,hm,?_⟩
  intro j hj
  apply (low_iff (bounded val _ hj)).mpr
  intro mem
  have m := (img_mem p (by decide : 512 ∈ goods)).mpr mem
  rw [rel j hj] at m
  have pe : p.f 512 = g := by simp [p,transposition,swap]
  rw [pe] at m
  exact notin j hj m

theorem spare_single {y : Allocation} (hy : legal y = true) (free : LastFree y)
    (ct : pop (occupied y) = 9) : spare y = 512 := by
  obtain ⟨hs,_,eq,n⟩ := leftovers hy
  have mem : 512 ∈ items (spare y) := by
    have hm : 512 ∈ items (spare y ||| occupied y) := by rw [eq]; decide
    apply (in_union.mp hm).resolve_right
    intro bad
    obtain ⟨i,hi,hit⟩ := (occ_mem _ _).mp bad
    exact (low_iff (bounded hy _ hi)).mp (free i hi) hit
  obtain ⟨_,_,e,c⟩ := delete_split hs mem
  have z : spare y - 512 = 0 := by
    apply Classical.byContradiction
    intro ne
    have h := positive_pop (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hs) ne
    omega
  rw [z] at e
  simpa using e.symm

#print axioms normalize
#print axioms spare_single
end Ten.Rename
