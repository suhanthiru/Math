/- Interpretation of the packed signed literals used by the replayer.
   All facts about masks and rows here are symbolic Lean proofs. -/
import Semantics
open Ten
namespace Ten.Semantics

abbrev Weights := Nat → Int

def present (i a g : Nat) : Int :=
  if g / 10 = i ∧ a.testBit (g % 10) then 1 else 0

def scores (w : Weights) (i a : Nat) : Int :=
  dot (present i a) w (List.range 40)

def hi (n : Nat) := n / 1024 % 1024
def lo (n : Nat) := n % 1024
def row (n : Nat) := n / 1048576 - 1

def evaluation (w : Weights) (π : List Nat) (z : Int) : Prop :=
  let n := z.natAbs
  if z = 0 then False
  else if n < 26 then
    (0 < z ↔ n = 1 ∨ (2 ≤ n ∧ π = ords[n-2]!.toList))
  else
    if 0 < z then scores w (row n) (lo n) < scores w (row n) (hi n)
    else scores w (row n) (hi n) < scores w (row n) (lo n)

theorem eval_one (w : Weights) (π : List Nat) : evaluation w π 1 := by
  simp [evaluation]

theorem eval_consistent (w : Weights) (π : List Nat) : Consistent (evaluation w π) := by
  intro z h hh
  unfold evaluation at *
  simp only [Int.natAbs_neg] at hh
  by_cases hz : z = 0
  · subst z; simp at h
  have hz' : -z ≠ 0 := by omega
  by_cases hn : z.natAbs < 26
  · simp only [hz,hz',if_false,hn,if_true] at h hh
    have ht := h.trans hh.symm
    omega
  · simp only [hz,hz',if_false,hn] at h hh
    split at h <;> split at hh <;> omega

theorem eval_priorities (w : Weights) (π : List Nat) : priorities (evaluation w π) π := by
  intro k hl hu neg
  apply Classical.byContradiction
  intro neq
  apply neg
  change evaluation w π (-(k : Int))
  have h0 : -(k : Int) ≠ 0 := by omega
  have h1 : ¬ 0 < -(k : Int) := by omega
  have h2 : k ≠ 1 := by omega
  have he : (-(k : Int)).natAbs = k := by simp
  simp only [evaluation, he, h0, h1, hu, if_false, if_true]
  exact ⟨False.elim, fun h => h.elim h2 (fun t => neq t.2)⟩

theorem delta {f g h k : Nat → Int} (w : Weights) (xs : List Nat)
    (eq : ∀ j, f j - g j = h j - k j) :
    dot f w xs - dot g w xs = dot h w xs - dot k w xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have q := congrArg (fun z => z * w a) (eq a)
    simp only [Int.sub_mul] at q
    simp only [dot]
    omega

theorem cancel_scores (w : Weights) (i a b : Nat) :
    scores w i a - scores w i b =
    scores w i (a ^^^ (a &&& b)) - scores w i (b ^^^ (a &&& b)) := by
  apply delta
  intro j
  simp only [present,Nat.testBit_xor,Nat.testBit_and]
  by_cases he : j / 10 = i
  · cases ha : a.testBit (j % 10) <;> cases hb : b.testBit (j % 10) <;>
      simp [he,ha,hb,Bool.xor]
  · simp [he]

theorem scores_nonneg {w : Weights} (hw : ∀ j, 0 ≤ w j) (i a : Nat) :
    0 ≤ scores w i a := by
  apply nonnegDot _ _ hw
  intro j _
  unfold present
  split <;> omega

theorem scores_zero (w : Weights) (i : Nat) : scores w i 0 = 0 := by
  unfold scores
  generalize List.range 40 = xs
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [dot,ih]
    simp [present]

def pack (i a b : Nat) := ((i+1)*1024+a)*1024+b

theorem unpack {i a b : Nat} (ha : a < 1024) (hb : b < 1024) :
    row (pack i a b) = i ∧ hi (pack i a b) = a ∧ lo (pack i a b) = b ∧
    26 ≤ pack i a b := by
  unfold row hi lo pack
  omega

theorem packed_pos (w : Weights) (π : List Nat) {i a b : Nat}
    (ha : a < 1024) (hb : b < 1024) :
    evaluation w π ((pack i a b : Int)) ↔ scores w i b < scores w i a := by
  obtain ⟨h1,h2,h3,h4⟩ := unpack (i:=i) ha hb
  have h5 : ¬pack i a b < 26 := by omega
  have h6 : ((pack i a b : Int)) ≠ 0 := by omega
  have h7 : 0 < ((pack i a b : Int)) := by omega
  simp only [evaluation,Int.natAbs_ofNat,h6,h5,h7,if_false,if_true,h1,h2,h3]

theorem packed_neg (w : Weights) (π : List Nat) {i a b : Nat}
    (ha : a < 1024) (hb : b < 1024) :
    evaluation w π (-(pack i a b : Int)) ↔ scores w i a < scores w i b := by
  obtain ⟨h1,h2,h3,h4⟩ := unpack (i:=i) ha hb
  have h5 : ¬pack i a b < 26 := by omega
  have h6 : -((pack i a b : Int)) ≠ 0 := by omega
  have h7 : ¬ 0 < -((pack i a b : Int)) := by omega
  simp only [evaluation,Int.natAbs_neg,Int.natAbs_ofNat,h6,h5,h7,if_false,if_true,h1,h2,h3]

theorem eval_reflects (w : Weights) (π : List Nat) (hw : ∀ j, 0 ≤ w j)
    (hd : distinct (scores w)) : reflects (evaluation w π) (scores w) := by
  intro i hi a b ha hb
  let u := a ^^^ (a &&& b)
  let v := b ^^^ (a &&& b)
  have hb0 : a &&& b < 1024 := Nat.and_lt_two_pow (n:=10) a hb
  have hu : u < 1024 := Nat.xor_lt_two_pow (n:=10) ha hb0
  have hv : v < 1024 := Nat.xor_lt_two_pow (n:=10) hb hb0
  have eq : scores w i a - scores w i b = scores w i u - scores w i v :=
    cancel_scores w i a b
  have hn : ¬ evaluation w π (-1) := eval_consistent w π 1 (eval_one w π)
  change (evaluation w π
    (if u == v then -1
     else if u == 0 || v == 0 then (if u > v then 1 else -1)
     else (if u > v then 1 else -1) * Int.ofNat (pack i (max u v) (min u v)))) ↔ _
  by_cases same : u = v
  · rw [same] at eq
    have eqv : scores w i a = scores w i b := by omega
    simp [same,hn,eqv]
    exact Int.lt_irrefl _
  have ne : (u == v) = false := by simp [same]
  simp only [ne,Bool.false_eq_true,if_false]
  by_cases h0 : u = 0
  · have hp : ¬ (0:Nat) > v := Nat.not_lt_zero _
    have hs : scores w i u = 0 := h0 ▸ scores_zero w i
    have hh : 0 ≤ scores w i v := scores_nonneg hw i v
    simp only [hp,h0,beq_self_eq_true,Bool.true_or,if_true,if_false,hn]
    simp <;> omega
  by_cases h1 : v = 0
  · have hp : u > 0 := Nat.pos_of_ne_zero h0
    have hs : scores w i v = 0 := h1 ▸ scores_zero w i
    have hh : 0 ≤ scores w i u := scores_nonneg hw i u
    have hne := hd i hi u v hu hv same
    simp only [hp,h1,beq_self_eq_true,Bool.or_true,if_true,eval_one]
    simp <;> omega
  have nz : (u == 0 || v == 0) = false := by simp [h0,h1]
  simp only [nz,Bool.false_eq_true,if_false]
  by_cases h : u > v
  · simp only [h,if_true,Nat.max_eq_left (Nat.le_of_lt h),Nat.min_eq_right (Nat.le_of_lt h),Int.one_mul]
    exact (packed_pos (i:=i) w π hu hv).trans (by omega)
  · have hl : u ≤ v := Nat.le_of_not_gt h
    simp only [h,if_false,Nat.max_eq_right hl,Nat.min_eq_left hl,Int.neg_mul,Int.one_mul]
    exact (packed_neg (i:=i) w π hv hu).trans (by omega)


theorem low_bit (n g : Nat) :
    (n % 1024).testBit (g % 10) = n.testBit (g % 10) := by
  have h : (g % 10) < 10 := Nat.mod_lt g (by decide)
  simpa only [decide_eq_true h,Bool.true_and] using Nat.testBit_mod_two_pow n 10 (g % 10)

theorem dot_difference {f g h : Nat → Int} (w : Weights) (xs : List Nat)
    (he : ∀ t, f t = g t - h t) :
    dot f w xs = dot g w xs - dot h w xs := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    rw [dot,dot,dot,he,Int.sub_mul,ih]
    omega

theorem packed_coord {z : Int} (h : wellNamed z = true) (g : Nat) :
    let n := z.natAbs
    let a := present (row n) (hi n) g
    let b := present (row n) (lo n) g
    coord z g = if 0 < z then a - b else b - a := by
  unfold wellNamed at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1,_,_,_,h5⟩ := h
  have hne : z ≠ 0 := by omega
  have he := congrArg (fun a => a.testBit (g % 10)) h5
  simp only [Nat.testBit_and,low_bit] at he
  simp only [present,hi,lo,row,coord,low_bit]
  by_cases eq : z.natAbs / 1048576 = g/10 + 1
  · have same : g/10 = z.natAbs / 1048576 - 1 := by omega
    simp only [eq,Nat.add_sub_cancel]
    cases ha : (z.natAbs / 1024).testBit (g%10) <;>
      cases hb : z.natAbs.testBit (g%10) <;>
        simp [ha,hb,eq] at he ⊢ <;> split <;> split <;> omega
  · have diff : g/10 ≠ z.natAbs / 1048576 - 1 := by omega
    simp [eq,diff]

theorem eval_interprets (w : Weights) (π : List Nat) (hw : ∀ j, 0 ≤ w j)
    (hd : distinct (scores w)) : Interprets w (evaluation w π) := by
  refine ⟨hw,?_⟩
  intro z ok h
  have hc := packed_coord ok
  unfold wellNamed at ok
  simp only [decide_eq_true_eq] at ok
  obtain ⟨h1,h2,h3,h4,_⟩ := ok
  have hi' : row z.natAbs ∈ N := by
    simp only [row,N,List.mem_cons,List.not_mem_nil]; omega
  have ha : hi z.natAbs < 1024 := Nat.mod_lt _ (by decide)
  have hb : lo z.natAbs < 1024 := Nat.mod_lt _ (by decide)
  have hne : hi z.natAbs ≠ lo z.natAbs := by unfold hi lo; omega
  have nz := hd _ hi' _ _ ha hb hne
  have h0 : z ≠ 0 := by omega
  have h26 : ¬z.natAbs < 26 := by omega
  simp only [evaluation,h0,h26,if_false] at h
  unfold gap
  by_cases pos : 0 < z
  · simp only [pos,if_true] at h hc
    rw [dot_difference w _ hc]
    change scores w (row z.natAbs) (hi z.natAbs) - scores w (row z.natAbs) (lo z.natAbs) < 0
    omega
  · simp only [pos,if_false] at h hc
    rw [dot_difference w _ hc]
    change scores w (row z.natAbs) (lo z.natAbs) - scores w (row z.natAbs) (hi z.natAbs) < 0
    omega


/-- Which initial clauses may occur in the data. -/
def admitted (x : Allocation) (facts : List Clause) : Step → Prop
  | .given c => c ∈ facts ∨ ∃ b, usable x b = true ∧ c = offered x b
  | _ => True

/-- Under nonnegative weights and distinct bundle scores, no terminal
    assignment satisfying the graph facts can have an accepted refutation.
    No Boolean consistency, packing, or menu semantics are assumed. -/
theorem excludes_case {w : Weights} {π : List Nat} {x : Allocation}
    {facts : List Clause} {ss : List Step}
    (hw : ∀ j, 0 ≤ w j) (hd : distinct (scores w))
    (perm : ∀ i, i ∈ π ↔ i ∈ N) (hx : legal x = true)
    (hh : ∀ c, c ∈ facts → Sat (evaluation w π) c)
    (allowed : ∀ s, s ∈ ss → admitted x facts s)
    (ok : accepts ss #[] = true) : ¬ terminal (scores w) x π := by
  intro maximum
  apply refutation (eval_interprets w π hw hd) (eval_consistent w π) (eval_one w π) ss _ ok
  intro s hs
  have hc := allowed s hs
  cases s with
  | given c =>
    rcases hc with hc | ⟨b,hb,rfl⟩
    · exact hh c hc
    · exact offered_sound (eval_consistent w π) (eval_one w π) (eval_reflects w π hw hd)
        hd hx perm (eval_priorities w π) maximum b hb
  | dual _ => trivial
  | derived _ _ => trivial

#print axioms excludes_case
end Ten.Semantics
