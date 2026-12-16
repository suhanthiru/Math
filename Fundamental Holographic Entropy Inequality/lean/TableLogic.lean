/- Generic soundness lemmas for the kernel check of the doubled T8 map.
   Nothing here depends on the table data. The lookup functions are
   parameters, so every lemma holds for any table. The computational
   obligations are discharged separately by kernel evaluation. -/
import Graph

namespace T8V
open Interval

/-! ## Counting bits -/

/-- Number of set bits of `z` below position `n`. -/
def bc : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, z => bc n z + (if z.testBit n then 1 else 0)

/-- `popLe k z` decides that `z` has at most `k` set bits, by repeatedly
    clearing the highest set bit. All operations are kernel accelerated. -/
def popLe : Nat → Nat → Bool
  | 0, z => z == 0
  | k+1, z => z == 0 || popLe k (z - 2 ^ z.log2)

theorem bc_zero (n : Nat) : bc n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bc, ih]

theorem bits_clear {z : Nat} (h : z ≠ 0) (i : Nat) :
    (z - 2 ^ z.log2).testBit i = (z.testBit i && decide (i ≠ z.log2)) := by
  have h1 := Nat.log2_self_le h
  have h2 : z < 2 ^ (z.log2 + 1) := Nat.lt_log2_self
  generalize z.log2 = L at h1 h2 ⊢
  have hr : z - 2 ^ L < 2 ^ L := by rw [Nat.pow_succ] at h2; omega
  have hz : z = 2 ^ L + (z - 2 ^ L) := by omega
  generalize z - 2 ^ L = r at hr hz ⊢
  subst hz
  rcases Nat.lt_trichotomy i L with hi | rfl | hi
  · rw [Nat.testBit_two_pow_add_gt hi]; simp [Nat.ne_of_lt hi]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr]; simp
  · have a : r < 2 ^ i := Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega))
    have b : 2 ^ L + r < 2 ^ i := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show L + 1 ≤ i by omega)
      rw [Nat.pow_succ] at this; omega
    rw [Nat.testBit_lt_two_pow a, Nat.testBit_lt_two_pow b]; simp

theorem bc_clear {z : Nat} (h : z ≠ 0) (n : Nat) :
    bc n z = bc n (z - 2 ^ z.log2) + (if z.log2 < n then 1 else 0) := by
  have top := Nat.testBit_log2 h
  induction n with
  | zero => simp [bc]
  | succ n ih =>
    simp only [bc, bits_clear h n]
    rw [ih]
    by_cases e : n = z.log2
    · subst e; simp [top]
    · have : (z.log2 < n + 1) = (z.log2 < n) := by
        apply propext; omega
      by_cases t : z.testBit n <;> simp [t, e, this] <;> split <;> omega

theorem popLe_sound : ∀ (k z : Nat), popLe k z = true → ∀ n, bc n z ≤ k
  | 0, z, h, n => by
    simp [popLe] at h; subst h; simp [bc_zero]
  | k+1, z, h, n => by
    by_cases hz : z = 0
    · subst hz; simp [bc_zero]
    · simp [popLe, hz] at h
      have ih := popLe_sound k _ h n
      rw [bc_clear hz n]
      split <;> omega

/-! ## Sums and distances on bit words -/

def sumBelow (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumBelow g n + g n

theorem sumBelow_shift (g : Nat → Nat) (n : Nat) :
    sumBelow g (n+1) = g 0 + sumBelow (fun i => g (i+1)) n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    show sumBelow g (n+1) + g (n+1) = g 0 + (sumBelow (fun i => g (i+1)) n + g (n+1))
    rw [ih]; omega

theorem mass_eq_sum {n : Nat} (g : Nat → Nat) :
    mass (n := n) (fun i => g i.val) = sumBelow g n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    show g 0 + mass (n := n) (fun i => g i.succ.val) = _
    rw [sumBelow_shift]
    simp only [Fin.val_succ]
    rw [ih (fun i => g (i+1))]

theorem bc_eq_sum (n z : Nat) :
    bc n z = sumBelow (fun i => if z.testBit i then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bc, sumBelow, ih]

/-- The 0/1 word given by the low `n` bits of `a`. -/
def bitw (n a : Nat) : Word n := fun i => if a.testBit i.val then 1 else 0

theorem dist_bitw (n a b : Nat) : dist (bitw n a) (bitw n b) = bc n (a ^^^ b) := by
  unfold dist bitw
  have e : (fun j : Fin n => gap (if a.testBit j.val then 1 else 0)
      (if b.testBit j.val then 1 else 0)) =
      fun j : Fin n => (fun i => if (a ^^^ b).testBit i then 1 else 0) j.val := by
    funext j
    simp only [Nat.testBit_xor]
    cases a.testBit j.val <;> cases b.testBit j.val <;> rfl
  rw [e]
  exact (mass_eq_sum _).trans (bc_eq_sum _ _).symm

theorem mass_zero {n : Nat} (g : Word n) (h : ∀ j, g j = 0) : mass g = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show g 0 + mass (n := n) (fun i => g i.succ) = 0
    rw [h 0, ih _ (fun j => h j.succ)]

theorem mass_single {n : Nat} (g : Word n) (i : Fin n) (h : ∀ j, j ≠ i → g j = 0) :
    mass g = g i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    show g 0 + mass (n := n) (fun i => g i.succ) = g i
    cases i using Fin.cases with
    | zero =>
      rw [mass_zero _ (fun j => h j.succ (Fin.succ_ne_zero j))]; rfl
    | succ k =>
      rw [h 0 (Fin.succ_ne_zero k).symm, ih (fun j => g j.succ) k
        (fun j hj => h j.succ (fun e => hj (Fin.succ_inj.mp e)))]
      omega

/-! ## Encoding inputs as masks -/

def enc : {n : Nat} → Word n → Nat
  | 0, _ => 0
  | _+1, v => (if v 0 = 0 then 0 else 1) + 2 * enc (fun i => v i.succ)

theorem enc_testBit : ∀ {n : Nat} (v : Word n) (j : Nat),
    (enc v).testBit j = if h : j < n then decide (v ⟨j, h⟩ ≠ 0) else false
  | 0, v, j => by simp [enc]
  | n+1, v, j => by
    show (((if v 0 = 0 then 0 else 1) + 2 * enc (fun i => v i.succ))).testBit j = _
    have hb : (if v 0 = 0 then 0 else 1) ≤ 1 := by split <;> omega
    generalize hB : (if v 0 = 0 then 0 else 1) = b at hb ⊢
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      have : (b + 2 * enc (fun i => v i.succ)) % 2 = b := by omega
      rw [this]; subst hB
      by_cases z : v 0 = 0 <;> simp [z] <;> rfl
    | succ j =>
      rw [Nat.testBit_succ]
      have : (b + 2 * enc (fun i => v i.succ)) / 2 = enc (fun i => v i.succ) := by omega
      rw [this, enc_testBit]
      by_cases hj : j < n
      · simp [hj, show j + 1 < n + 1 by omega]
      · simp [hj, show ¬ j + 1 < n + 1 by omega]

theorem enc_lt {n : Nat} (v : Word n) : enc v < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [enc_testBit]; simp [show ¬ i < n by omega]

/-! ## Legality of masks -/

def pinOn (t i : Nat) : Bool := decide (t ∈ (T8.left.getD i ([], 0)).1)

/-- Some terminal realizes bit values `a` at column `i` and `b` at `j`. -/
def allowed (i j : Nat) (a b : Bool) : Bool :=
  (List.range 9).any fun t => pinOn t i == a && pinOn t j == b

def legalM (m : Nat) : Prop :=
  ∀ i, i < 27 → ∀ j, j < 27 → allowed i j (m.testBit i) (m.testBit j) = true

theorem p_pin : ∀ (t : Fin 9) (i : Fin 27),
    decide (T8.p t i ≠ 0) = pinOn t.val i.val := by decide

theorem p_cases : ∀ (t : Fin 9) (i : Fin 27),
    T8.p t i = 0 ∨ T8.p t i = T8.width i := by decide

theorem width_pos : ∀ i : Fin 27, 0 < T8.width i := by decide

theorem value_cases (x : T8.domain) (i : Fin 27) :
    x.val i = 0 ∨ x.val i = T8.width i := by
  obtain ⟨t, e, _⟩ := x.property i i
  rw [e]; exact p_cases t i

theorem legal_enc (x : T8.domain) : legalM (enc x.val) := by
  intro i hi j hj
  obtain ⟨t, e1, e2⟩ := x.property ⟨i, hi⟩ ⟨j, hj⟩
  rw [enc_testBit, enc_testBit]
  simp only [hi, hj, dite_true, e1, e2, p_pin]
  simp only [allowed, List.any_eq_true, List.mem_range]
  exact ⟨t.val, t.isLt, by simp⟩

/-! ## Pruned enumeration -/

def ruleZ : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 8, 0, 16, 0,
  0, 32, 0, 528, 0, 0, 0, 264, 0, 0, 0, 128, 32, 0, 0, 65, 1024, 32, 16512, 0, 264,
  0, 528, 0, 16, 0, 40, 0, 8, 0, 4144, 0, 0, 2]
def ruleO : List Nat := List.replicate 54 0

/-- Earlier bits that must be clear, or set, when bit `d` equals `b`. -/
def zeroM (d : Nat) (b : Bool) : Nat := ruleZ.getD (2 * d + if b then 1 else 0) 0
def oneM (d : Nat) (b : Bool) : Nat := ruleO.getD (2 * d + if b then 1 else 0) 0

theorem rule_spec : ∀ d, d < 27 → ∀ b : Bool, ∀ i, i < 27 →
    (zeroM d b).testBit i = (decide (i < d) && !allowed i d true b) ∧
    (oneM d b).testBit i = (decide (i < d) && !allowed i d false b) := by
  decide +kernel

theorem rule_lt : ∀ d, d < 27 → ∀ b : Bool, zeroM d b < 2 ^ d ∧ oneM d b < 2 ^ d := by
  decide +kernel

def stepOK (d pre : Nat) (b : Bool) : Bool :=
  (pre &&& zeroM d b == 0) && (pre &&& oneM d b == oneM d b)

theorem bit_of_mask {z d i : Nat} (h : z < 2 ^ d) (hz : z.testBit i = true) : i < d := by
  apply Nat.lt_of_not_le
  intro hi
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hi))] at hz
  contradiction

theorem step_of_legal {m d : Nat} (hl : legalM m) (hd : d < 27) :
    stepOK d (m % 2 ^ d) (m.testBit d) = true := by
  obtain ⟨hz, ho⟩ := rule_lt d hd (m.testBit d)
  simp only [stepOK, Bool.and_eq_true, beq_iff_eq]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.zero_testBit]
    cases e : (zeroM d (m.testBit d)).testBit i
    · simp
    · have hi := bit_of_mask hz e
      have spec := (rule_spec d hd (m.testBit d) i (by omega)).1
      rw [e] at spec
      have hal := hl i (by omega) d hd
      cases hm : m.testBit i
      · simp
      · rw [hm] at hal; simp [hal] at spec
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
    cases e : (oneM d (m.testBit d)).testBit i
    · simp
    · have hi := bit_of_mask ho e
      have spec := (rule_spec d hd (m.testBit d) i (by omega)).2
      rw [e] at spec
      have hal := hl i (by omega) d hd
      cases hm : m.testBit i
      · rw [hm] at hal; simp [hal] at spec
      · simp [hi]

theorem mod_succ (m d : Nat) :
    m % 2 ^ (d+1) = m % 2 ^ d ||| (if m.testBit d then 2 ^ d else 0) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or]
  by_cases hi : i = d
  · subst hi; cases m.testBit i <;> simp
  · have : (i < d + 1) = (i < d) := propext (by omega)
    split <;> simp [this, Ne.symm hi]

/-- Depth-first search over consistent prefixes, bit `d` at depth `d`. -/
def dfs (leaf : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, pre => leaf pre
  | n+1, d, pre =>
      (!stepOK d pre false || dfs leaf n (d+1) pre) &&
      (!stepOK d pre true || dfs leaf n (d+1) (pre ||| 2 ^ d))

theorem dfs_sound (leaf : Nat → Bool) : ∀ (n d pre : Nat), dfs leaf n d pre = true →
    d + n ≤ 27 → ∀ m, legalM m → m % 2 ^ d = pre → leaf (m % 2 ^ (d+n)) = true
  | 0, d, pre, h, _, m, _, hm => by simpa [dfs, hm] using h
  | n+1, d, pre, h, hb, m, hl, hm => by
    have hs := step_of_legal hl (show d < 27 by omega)
    rw [hm] at hs
    simp only [dfs, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rw [show d + (n+1) = (d+1) + n by omega]
    apply dfs_sound leaf n (d+1) _ _ (by omega) m hl (mod_succ m d)
    cases hb' : m.testBit d
    · rw [hb'] at hs
      have := h.1.resolve_left (by simp [hs])
      simpa [hm] using this
    · rw [hb'] at hs
      have := h.2.resolve_left (by simp [hs])
      simpa [hm] using this

/-! ## Leaf tests and the doubled table -/

def wL : List Nat := [2, 4, 4, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 2,
  2, 2, 6, 6, 2]
/-- Twice the weight of column `d`. -/
def wD (d : Nat) : Nat := wL.getD d 0

theorem wD_spec : ∀ i : Fin 27, wD i.val = 2 * T8.width i := by decide

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allBelow p n

theorem allBelow_sound (p : Nat → Bool) : ∀ n, allBelow p n = true → ∀ i, i < n → p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n+1, h, i, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases e : i = n
    · subst e; exact h.1
    · exact allBelow_sound p n h.2 i (by omega)

/-- Clearing a set bit `d` of a stored word gives either an unstored word or
    an image within `wD d` bits. `idOf` returns zero exactly when absent. -/
def edgeOK (idOf F : Nat → Nat) (m d : Nat) : Bool :=
  !m.testBit d || idOf (m ^^^ 2 ^ d) == 0 || popLe (wD d) (F m ^^^ F (m ^^^ 2 ^ d))

def leafOK (idOf F : Nat → Nat) (m : Nat) : Bool :=
  idOf m != 0 && allBelow (edgeOK idOf F m) 27

theorem table_ok (leaf good : Nat → Bool) (s : Nat) (hs : s ≤ 27)
    (top : dfs good s 0 0 = true)
    (each : ∀ pre, good pre = true → dfs leaf (27 - s) s pre = true) :
    ∀ m, m < 2 ^ 27 → legalM m → leaf m = true := by
  intro m hm hl
  have h1 := dfs_sound _ s 0 0 top (by omega) m hl (by simp [Nat.mod_one])
  simp only [Nat.zero_add] at h1
  have h2 := dfs_sound leaf (27 - s) s _ (each _ h1) (by omega) m hl rfl
  rwa [show s + (27 - s) = 27 by omega, Nat.mod_eq_of_lt hm] at h2

/-- Every list entry satisfies `P`, stated so that a list of proofs can be
    given with an anonymous constructor. -/
def AllTrue (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | a :: l => P a ∧ AllTrue P l

theorem AllTrue.mem {P : Nat → Prop} : ∀ {l : List Nat}, AllTrue P l → ∀ a, a ∈ l → P a
  | [], _, a, h => absurd h (List.not_mem_nil)
  | b :: l, ⟨hb, hl⟩, a, h => by
    rcases List.mem_cons.1 h with e | e
    · exact e ▸ hb
    · exact AllTrue.mem hl a e

def fmap (F : Nat → Nat) (x : T8.domain) : Word 100 := bitw 100 (F (enc x.val))

theorem enc_flip (x y : T8.domain) (i : Fin 27) (hx : x.val i ≠ 0) (hy : y.val i = 0)
    (same : ∀ j, j ≠ i → x.val j = y.val j) :
    enc y.val = enc x.val ^^^ 2 ^ i.val := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_xor, enc_testBit, enc_testBit, Nat.testBit_two_pow]
  by_cases hj : j < 27
  · by_cases e : j = i.val
    · subst e; simp [hx, hy]
    · have := same ⟨j, hj⟩ (fun h => e (congrArg Fin.val h))
      simp [hj, this, Ne.symm e]
  · simp [hj]; omega

theorem dist_flip (x y : T8.domain) (i : Fin 27) (hx : x.val i = T8.width i)
    (hy : y.val i = 0) (same : ∀ j, j ≠ i → x.val j = y.val j) :
    dist x.val y.val = T8.width i := by
  unfold dist
  rw [mass_single _ i (fun j hj => by simp [same j hj, gap])]
  simp [hx, hy, gap]

theorem doubled (idOf F : Nat → Nat)
    (hall : ∀ m, m < 2 ^ 27 → legalM m → leafOK idOf F m = true)
    (pins : ∀ t, fmap F (T8.terminal t) = T8.doubledPin t) :
    T8.DoubledTable (fmap F) := by
  have ok (x : T8.domain) := hall _ (enc_lt x.val) (legal_enc x)
  -- The edge bound when `x` has the bit and `y` does not.
  have one (x y : T8.domain) (i : Fin 27) (hx : x.val i ≠ 0) (hy : y.val i = 0)
      (same : ∀ j, j ≠ i → x.val j = y.val j) :
      dist (fmap F x) (fmap F y) ≤ 2 * dist x.val y.val := by
    have hw : x.val i = T8.width i := (value_cases x i).resolve_left hx
    rw [dist_flip x y i hw hy same, fmap, fmap, dist_bitw, ← wD_spec i,
      enc_flip x y i hx hy same]
    have lx := ok x
    have ly := ok y
    simp only [leafOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at lx ly
    have e := allBelow_sound _ 27 lx.2 i.val i.isLt
    rw [enc_flip x y i hx hy same] at ly
    have bit : (enc x.val).testBit i.val = true := by
      rw [enc_testBit]; simp [hx]
    simp only [edgeOK, bit, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at e
    exact popLe_sound _ _ (e.resolve_left ly.1) 100
  refine ⟨pins, ?_, ?_⟩
  · intro x i; simp only [fmap, bitw]; split <;> omega
  · intro x y ⟨i, hne, same⟩
    rcases value_cases x i with hx | hx
    · have hy : y.val i ≠ 0 := fun h => hne (hx.trans h.symm)
      rw [Compatible.reflected, Compatible.reflected x.val]
      exact one y x i hy hx (fun j hj => (same j hj).symm)
    · have hx0 : x.val i ≠ 0 := by have := width_pos i; omega
      have hy : y.val i = 0 := by
        rcases value_cases y i with h | h
        · exact h
        · exact absurd (hx.trans h.symm) hne
      exact one x y i hx0 hy same

end T8V
