/- Paths, cycles and simultaneous substitution of unused old goods.
    A label is an unallocated parcel. The same label may occur repeatedly
    in plan.virtual. The theorem checks physical exclusivity in plan.result. -/
import Masks
open Ten Ten.Semantics Ten.Progress
namespace Ten.Exchange

structure Plan where
  head : Nat → Nat
  base : Allocation
  label : Allocation
  substitute : Nat → Bool
  leftover : Allocation

def Plan.extra (p : Plan) (i : Nat) :=
  if p.substitute i then p.leftover i else p.label i
def Plan.virtual (p : Plan) (i : Nat) := p.base i ||| p.label i
def Plan.result (p : Plan) : Allocation := fun i => p.base i ||| p.extra i

/-- The base at i comes from its successor. If a free label is replaced,
    the replacement must be in i's own old bundle, outside the part taken
    from i. These are constraints on the original bundles only. -/
structure Routing (x : Allocation) (p : Plan) : Prop where
  head : ∀ i, i ∈ N → p.head i ∈ N
  inj : ∀ i, i ∈ N → ∀ j, j ∈ N → p.head i = p.head j → i = j
  base : ∀ i, i ∈ N → Under (p.base i) (x (p.head i))
  free : ∀ i, i ∈ N → ∀ j, j ∈ N → Apart (p.label i) (x j)
  old : ∀ i, i ∈ N → p.substitute i = true → Under (p.leftover i) (x i)
  left : ∀ i, i ∈ N → p.substitute i = true → ∀ j, j ∈ N →
         p.head j = i → Apart (p.leftover i) (p.base j)
  spend : ∀ i, i ∈ N → p.substitute i = false → ∀ j, j ∈ N →
          p.substitute j = false → i ≠ j → Apart (p.label i) (p.label j)
  limits : ∀ i, i ∈ N → p.base i < 1024 ∧ p.extra i < 1024

structure Justified (u : Values) (x : Allocation) (p : Plan) : Prop where
  safe : ∀ i, i ∈ N → Safe u x (p.virtual i)
  gains : ∀ i, i ∈ N → x i = p.virtual i ∨ u i (x i) < u i (p.virtual i)
  active : ∃ i, i ∈ N ∧ u i (x i) < u i (p.virtual i)
  pair : ∀ i, i ∈ N → p.substitute i = true →
      p.base i ∈ goods ∧ p.leftover i ∈ goods ∧ p.base i ≠ p.leftover i ∧
      Covered x (p.base i) ∧ Covered x (p.leftover i)
  price : ∀ i, i ∈ N → p.substitute i = true → u i (p.label i) < u i (p.leftover i)

variable {x : Allocation} {p : Plan} {w : Weights}

theorem base_free (r : Routing x p) (i j : Nat) (hi : i ∈ N) (hj : j ∈ N) :
    Apart (p.base i) (p.label j) :=
  ((r.free j hj _ (r.head i hi)).symm).small (r.base i hi) (Under.refl _)

theorem base_extra (hx : legal x = true) (r : Routing x p)
    (i j : Nat) (hi : i ∈ N) (hj : j ∈ N) : Apart (p.base i) (p.extra j) := by
  unfold Plan.extra
  split
  · rename_i he
    by_cases e : p.head i = j
    · exact (r.left j hj he i hi e).symm
    · exact (disjoint hx (r.head i hi) hj e).small (r.base i hi) (r.old j hj he)
  · exact base_free r i j hi hj

theorem extras (hx : legal x = true) (r : Routing x p)
    (i j : Nat) (hi : i ∈ N) (hj : j ∈ N) (ne : i ≠ j) :
    Apart (p.extra i) (p.extra j) := by
  unfold Plan.extra
  cases si : p.substitute i <;> cases sj : p.substitute j <;> simp only [if_true,Bool.false_eq_true,if_false]
  · exact r.spend i hi si j hj sj ne
  · exact (r.free i hi j hj).small (Under.refl _) (r.old j hj sj)
  · exact (r.free j hj i hi).symm.small (r.old i hi si) (Under.refl _)
  · exact (disjoint hx hi hj ne).small (r.old i hi si) (r.old j hj sj)

theorem physical (hx : legal x = true) (r : Routing x p) : legal p.result = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply (Bool.and_eq_true _ _).mpr
  have hlim := r.limits i hi
  refine ⟨decide_eq_true (Nat.or_lt_two_pow (n:=10) hlim.1 hlim.2),List.all_eq_true.mpr ?_⟩
  intro j hj
  by_cases e : i = j
  · simp [e]
  · have nh := fun h => e (r.inj i hi j hj h)
    have hh := disjoint hx (r.head i hi) (r.head j hj) nh
    have ab := union_apart (hh.small (r.base i hi) (r.base j hj))
      (base_extra hx r i j hi hj) (base_extra hx r j i hj hi).symm (extras hx r i j hi hj e)
    exact (Bool.or_eq_true _ _).mpr (.inr ((beq_iff_eq _ _).mpr (apart_mask.mp ab)))

theorem replacement (hx : legal x = true) (r : Routing x p)
    (j : Justified (scores w) x p) {i : Nat} (hi : i ∈ N)
    (he : p.substitute i = true) :
    scores w i (p.virtual i) < scores w i (p.result i) := by
  change scores w i (p.base i ||| p.label i) < scores w i (p.base i ||| p.extra i)
  rw [score_add _ _ (base_free r i i hi hi),score_add _ _ (base_extra hx r i i hi hi)]
  have h : p.extra i = p.leftover i := by simp [Plan.extra,he]
  rw [h]
  have hp := j.price i hi he
  omega

theorem kept {i : Nat} (he : p.substitute i = false) : p.result i = p.virtual i := by
  simp [Plan.result,Plan.virtual,Plan.extra,he]

theorem exchange {π : List Nat} (hw : ∀ g, 0 ≤ w g) (hx : legal x = true)
    (ef : EFX (scores w) x) (ho : ∀ i, i ∈ π ↔ i ∈ N)
    (r : Routing x p) (j : Justified (scores w) x p) :
    Advance (scores w) π x p.result := by
  apply pareto ho (physical hx r)
  · intro i hi
    cases he : p.substitute i with
    | false => rw [kept he]; exact j.safe i hi
    | true =>
      obtain ⟨ha,hb,ne,hc,hd⟩ := j.pair i hi he
      have h : p.result i = p.base i ||| p.leftover i := by simp [Plan.result,Plan.extra,he]
      rw [h]
      exact safe_pair hw ef ha hb ne hc hd
  · intro i hi
    cases he : p.substitute i with
    | false => rw [kept he]; exact j.gains i hi
    | true =>
      right
      have h := replacement hx r j hi he
      rcases j.gains i hi with eq|lt
      · rw [eq]; exact h
      · omega
  · obtain ⟨i,hi,h⟩ := j.active
    refine ⟨i,hi,?_⟩
    cases he : p.substitute i with
    | false => rw [kept he]; exact h
    | true => have h' := replacement hx r j hi he; omega

#print axioms physical
#print axioms exchange
end Ten.Exchange
