import Packing.Certificates

/-! Reflection for the local coloring checks. Bit 4v+a records
an incidence of color a at the vertex v. -/
namespace Packing.Local
variable {g : Graph} {p q : Edge × Nat} {s r t i j : Nat}

def ink (p : Edge × Nat) : Nat :=
  (1 <<< (4*p.1.1 + p.2)) ||| (1 <<< (4*p.1.2 + p.2))

theorem bit (p : Edge × Nat) (i : Nat) : (ink p).testBit i = true ↔
    4*p.1.1 + p.2 = i ∨ 4*p.1.2 + p.2 = i := by
  simp [ink,Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow]

def Clear (s r : Nat) := s &&& r = 0

theorem Clear.iff : Clear s r ↔ ∀ i, s.testBit i = true → r.testBit i ≠ true := by
  constructor
  · intro eq i a b
    have h := congrArg (fun x => Nat.testBit x i) (show s &&& r = 0 from eq)
    simp [Nat.testBit_and,a,b] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr (fun k => h i (Bool.and_eq_true _ _ |>.mp k).1
      (Bool.and_eq_true _ _ |>.mp k).2)

theorem clear_or : Clear s (r ||| t) ↔ Clear s r ∧ Clear s t := by
  simp only [Clear.iff,Nat.testBit_or,Bool.or_eq_true,ne_eq,not_or,forall_and]

theorem clear_hit (h : Clear (ink p) (ink q)) (eq : p.2 = q.2) :
    disjoint p.1 q.1 = true := by
  have sep : ∀ x y, (p.1.1 = x ∨ p.1.2 = x) → (q.1.1 = y ∨ q.1.2 = y) → x ≠ y := by
    rintro x _ a b rfl
    apply Clear.iff.mp h (4*x+q.2)
    · rw [bit,eq]
      exact a.imp (fun k => by rw [k]) (fun k => by rw [k])
    · rw [bit]
      exact b.imp (fun k => by rw [k]) (fun k => by rw [k])
  simp only [disjoint,touches,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  grind

def scan (g : Graph) : List (Edge × Nat) → Nat → Bool
  | [], _ => true
  | p :: l, seen =>
    (if p.2 == 3 then l.all (pairOK g p) else (ink p &&& seen) == 0) &&
      scan g l (seen ||| ink p)

theorem scan_ok {l} (h : scan g l s = true) : checkPairs g l = true ∧
    ∀ p ∈ l, p.2 ≠ 3 → Clear (ink p) s := by
  induction l generalizing s with
  | nil => simp [checkPairs]
  | cons p l ih =>
    rw [scan,Bool.and_eq_true] at h
    obtain ⟨rest,clean⟩ := ih h.2
    rw [checkPairs,Bool.and_eq_true]
    refine ⟨⟨?_,rest⟩,?_⟩
    · by_cases hs : p.2 = 3
      · simpa [hs] using h.1
      apply List.all_eq_true.mpr
      intro q hq
      by_cases same : p.2 = q.2
      · have eq := (clear_or.mp (clean q hq (same ▸ hs))).2
        have dis := clear_hit (show Clear (ink p) (ink q) by
          rw [Clear,Nat.and_comm]; exact eq) same
        simp [pairOK,←same,hs,dis]
      · simp [pairOK,same]
    · intro q hq ne
      rcases List.mem_cons.mp hq with rfl|hq
      · simpa only [beq_iff_eq,if_neg ne] using h.1
      exact (clear_or.mp (clean q hq ne)).1

def verifyPaint (g : Graph) (c : List Nat) : Bool :=
  g.length == c.length && c.count 3 ≤ 2 && c.all (· ≤ 3) && scan g (g.zip c) 0

theorem verifies {c} (h : verifyPaint g c = true) : packing g c = true :=
  Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mp h).1,
    (scan_ok (Bool.and_eq_true _ _ |>.mp h).2).1⟩

end Packing.Local
