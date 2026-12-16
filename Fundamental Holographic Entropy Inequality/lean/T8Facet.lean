/- The facet rank of T8, with every graph entropy and the rank certified
   by kernel computation. Graph k has its terminals A..H and the purifier O at
   vertices 0..8 of a graph on Fin 50. Entropies of all 512 terminal patterns
   are certified (flows from below, explicit shores from above). The 254
   vectors are tight and linearly independent on the 254 regions other than
   ABCDEFGH. A star on ABCE gives a strict point. Together with `T8.valid`
   this is the facet statement in the static graph model. -/
import Facet.Top

namespace T8
open CutModel T8F T8F.D

/-- The region of A..H given by the bits of `q`, purifier on the other side. -/
def region (q : Nat) : Shore Terminal := fun t => decide (t.val < 8) && q.testBit t.val

theorem maskT_region (q : Nat) (hq : q < 256) : maskT (region q) = q := by
  apply Nat.eq_of_testBit_eq; intro t
  by_cases ht : t < 8
  · rw [maskT_bit _ t ht]; simp [region, ht]
  · have a : maskT (region q) < 2 ^ t :=
      Nat.lt_of_lt_of_le (maskT_lt _) (by
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show 8 ≤ t by omega); simpa using this)
    have b : q < 2 ^ t := Nat.lt_of_lt_of_le hq (by
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show 8 ≤ t by omega); simpa using this)
    rw [Nat.testBit_lt_two_pow a, Nat.testBit_lt_two_pow b]

theorem Sof_region (vals : List Nat) (q : Nat) (hq : q < 256) :
    Sof vals (region q) = vals.getD q 0 := by
  have h8 : region q 8 = false := by
    show (decide ((8 : Fin 9).val < 8) && q.testBit (8 : Fin 9).val) = false
    rfl
  simp only [Sof, h8, Bool.false_eq_true, ite_false]
  rw [maskT_region q hq]

/-- **Facet rank of T8.** The 254 graphs are realizable, tight and linearly
    independent, and the star is a realizable point with positive slack. -/
theorem facet :
    (∀ k, k < 254 → Entropy (toG (Eof k)) τ0 (Sof (Vof k)) ∧
        rhs (Sof (Vof k)) = lhs (Sof (Vof k))) ∧
    (∀ c : Nat → Int, (∀ q, 0 < q → q < 255 →
        sumR (fun k => c k * (Sof (Vof k) (region q) : Int)) 254 = 0) →
        ∀ k, k < 254 → c k = 0) ∧
    (Entropy (toG E254) τ0 (Sof V254) ∧ rhs (Sof V254) < lhs (Sof V254)) := by
  refine ⟨tight_all, ?_, ent254, rel254⟩
  intro c hc
  have len (k : Nat) (hk : k < 254) : 255 ≤ (Vof k).length := by
    have := rows_all k hk
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  apply independent 254 (fun k j => (mrow (Vof k)).getD j 0) (fun j i => (Acol i).getD j 0)
    dcert (by decide)
  · intro k hk i hi
    have h := rows_all k hk
    simp only [rowOK, Bool.and_eq_true] at h
    have e := T8V.allBelow_sound _ 254 h.2 i hi
    simp only [beq_iff_eq] at e
    rw [← dotZ_eq (mrow (Vof k)) (Acol i) 254 (mrow_length _ (len k hk))
      (unpackA_length _ _ _), e]
  · intro j hj
    refine Eq.trans ?_ (hc (j+1) (by omega) (by omega))
    apply sumR_congr
    intro k hk
    rw [mrow_getD _ (len k hk) j hj, Sof_region _ _ (by omega)]

#print axioms facet
end T8
