/- Generic lemmas for certifying graph entropies and linear independence.
   A min cut value is certified from below by a feasible flow and from above
   by an explicit shore. Independence of integer rows is certified by an
   integer matrix A with M A = d I and d ≠ 0. All lemmas hold for arbitrary
   data, so the generated certificates are not trusted. -/
import TableLogic

namespace T8F
open CutModel Interval

/-! ## Finite sums -/

def sumR (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumR f n + f n

theorem sumR_succ (f : Nat → Int) (n : Nat) : sumR f (n+1) = sumR f n + f n := rfl

theorem sumR_congr {f g : Nat → Int} : ∀ n, (∀ i, i < n → f i = g i) → sumR f n = sumR g n
  | 0, _ => rfl
  | n+1, h => by
    simp only [sumR]; rw [sumR_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem sumR_add (f g : Nat → Int) : ∀ n, sumR (fun i => f i + g i) n = sumR f n + sumR g n
  | 0 => rfl
  | n+1 => by simp only [sumR]; rw [sumR_add f g n]; omega

theorem sumR_sub (f g : Nat → Int) : ∀ n, sumR (fun i => f i - g i) n = sumR f n - sumR g n
  | 0 => rfl
  | n+1 => by simp only [sumR]; rw [sumR_sub f g n]; omega

theorem sumR_mul (a : Int) (f : Nat → Int) : ∀ n, sumR (fun i => a * f i) n = a * sumR f n
  | 0 => by simp [sumR]
  | n+1 => by simp only [sumR]; rw [sumR_mul a f n, Int.mul_add]

theorem sumR_zero : ∀ n, sumR (fun _ => 0) n = 0
  | 0 => rfl
  | n+1 => by simp only [sumR]; rw [sumR_zero n]; rfl

theorem sumR_single (a : Int) (x : Nat) : ∀ n, x < n →
    sumR (fun i => if x = i then a else 0) n = a
  | 0, h => absurd h (Nat.not_lt_zero x)
  | n+1, h => by
    simp only [sumR]
    by_cases e : x = n
    · subst e
      rw [sumR_congr _ (g := fun _ => 0) (fun i hi => by simp [Nat.ne_of_gt hi]), sumR_zero]
      simp
    · rw [sumR_single a x n (by omega)]; simp [e]

theorem sumR_comm (f : Nat → Nat → Int) (m : Nat) : ∀ n,
    sumR (fun i => sumR (fun j => f i j) m) n = sumR (fun j => sumR (fun i => f i j) n) m
  | 0 => by simp only [sumR]; exact (sumR_zero m).symm
  | n+1 => by
    simp only [sumR]
    rw [sumR_comm f m n, ← sumR_add]

/-! ## Cuts and flows -/

abbrev Edges := List (Nat × Nat × Nat)

def fin50 (x : Nat) : Fin 50 := ⟨x % 50, Nat.mod_lt _ (by decide)⟩

def toG (E : Edges) : Graph (Fin 50) := E.map fun e => (fin50 e.1, fin50 e.2.1, e.2.2)

/-- Indicator of a shore at a vertex number. -/
def ind (s : Shore (Fin 50)) (v : Nat) : Int := if s (fin50 v) then 1 else 0

def net : Edges → List Int → Nat → Int
  | (x, y, _) :: E, f :: fs, v =>
      ((if x = v then f else 0) - (if y = v then f else 0)) + net E fs v
  | _, _, _ => 0

def cross (s : Shore (Fin 50)) : Edges → List Int → Int
  | (x, y, _) :: E, f :: fs => f * (ind s x - ind s y) + cross s E fs
  | _, _ => 0

def capOK : Edges → List Int → Bool
  | (_, _, c) :: E, f :: fs => decide (f ≤ (c : Int)) && decide (-(c : Int) ≤ f) && capOK E fs
  | [], [] => true
  | _, _ => false

def inRange (E : Edges) : Bool := E.all fun e => decide (e.1 < 50) && decide (e.2.1 < 50)

theorem cross_le (s : Shore (Fin 50)) : ∀ (E : Edges) (fs : List Int), capOK E fs = true →
    cross s E fs ≤ (cost (toG E) s : Int)
  | [], [], _ => by simp [cross, cost, toG]
  | (x, y, c) :: E, f :: fs, h => by
    simp only [capOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := cross_le s E fs h.2
    simp only [cross, toG, List.map, cost] at ih ⊢
    have key : f * (ind s x - ind s y) ≤
        ((if s (fin50 x) = s (fin50 y) then 0 else c : Nat) : Int) := by
      unfold ind
      cases hx : s (fin50 x) <;> cases hy : s (fin50 y) <;> simp <;> omega
    push_cast at key ⊢
    omega
  | [], _ :: _, h => by simp [capOK] at h
  | _ :: _, [], h => by simp [capOK] at h

theorem exchange (s : Shore (Fin 50)) : ∀ (E : Edges) (fs : List Int), inRange E = true →
    sumR (fun v => ind s v * net E fs v) 50 = cross s E fs
  | [], fs, _ => by
    simp only [net, cross, Int.mul_zero]; exact sumR_zero 50
  | (x, y, c) :: E, [], _ => by
    simp only [net, cross, Int.mul_zero]; exact sumR_zero 50
  | (x, y, c) :: E, f :: fs, h => by
    simp only [inRange, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := exchange s E fs (by simpa [inRange] using h.2)
    simp only [net, cross]
    have pt : ∀ v, ind s v * (((if x = v then f else 0) - (if y = v then f else 0)) + net E fs v)
        = ((if x = v then f * ind s x else 0) - (if y = v then f * ind s y else 0))
          + ind s v * net E fs v := by
      intro v
      rw [Int.mul_add, Int.mul_sub]
      by_cases ex : x = v
      · subst ex
        by_cases ey : y = x
        · subst ey; simp [Int.mul_comm]
        · simp [ey, Int.mul_comm]
      · by_cases ey : y = v
        · subst ey; simp [ex, Int.mul_comm]
        · simp [ex, ey]
    rw [sumR_congr 50 (fun v _ => pt v), sumR_add, sumR_sub, sumR_single _ _ _ h.1.1,
      sumR_single _ _ _ h.1.2, ih, Int.mul_sub]

/-! ## Region certificates -/

/-- Signed flows, 10 bits per edge with offset 512. -/
def unpack (p : Nat) : Nat → List Int
  | 0 => []
  | n+1 => (((p % 1024 : Nat) : Int) - 512) :: unpack (p >>> 10) n

def allBelow := T8V.allBelow

/-- Terminals 0..7 lie on the source side exactly at the bits of `m`.
    Terminal 8 is the purifier, always on the other side. -/
def termSide (m t : Nat) : Bool := decide (t < 8) && m.testBit t

def shoreOf (q : Nat) : Shore (Fin 50) := fun v => q.testBit v.val

def regionOK (E : Edges) (val q fl m : Nat) : Bool :=
  let fs := unpack fl E.length
  capOK E fs &&
  allBelow (fun v => decide (v < 9) || net E fs v == 0) 50 &&
  (sumR (fun t => if termSide m t then net E fs t else 0) 9 == (val : Int)) &&
  allBelow (fun t => q.testBit t == termSide m t) 9 &&
  (cost (toG E) (shoreOf q) == val)

theorem region_sound (E : Edges) (val q fl m : Nat) (hr : inRange E = true)
    (h : regionOK E val q fl m = true) :
    (∀ s : Shore (Fin 50), (∀ t, t < 9 → s (fin50 t) = termSide m t) → val ≤ cost (toG E) s) ∧
    (∀ t, t < 9 → shoreOf q (fin50 t) = termSide m t) ∧ cost (toG E) (shoreOf q) = val := by
  simp only [regionOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hc, hcons⟩, hval⟩, hpin⟩, hcost⟩ := h
  refine ⟨?_, ?_, hcost⟩
  · intro s hs
    have hl := T8V.allBelow_sound _ 50 hcons
    have e1 : sumR (fun v => ind s v * net E (unpack fl E.length) v) 50 =
        sumR (fun t => if termSide m t then net E (unpack fl E.length) t else 0) 9 := by
      have split : ∀ k, k ≤ 41 → sumR (fun v => ind s v * net E (unpack fl E.length) v) (9 + k) =
          sumR (fun v => ind s v * net E (unpack fl E.length) v) 9 := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          rw [show 9 + (k+1) = (9 + k) + 1 by omega, sumR_succ, ih (by omega)]
          have := hl (9 + k) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
          rw [this.resolve_left (by omega), Int.mul_zero, Int.add_zero]
      rw [show (50 : Nat) = 9 + 41 by rfl, split 41 (Nat.le_refl _)]
      apply sumR_congr
      intro t ht
      unfold ind
      rw [hs t ht]
      split <;> simp
    have := exchange s E (unpack fl E.length) hr
    have le := cross_le s E _ hc
    omega
  · intro t ht
    have := T8V.allBelow_sound _ 9 hpin t ht
    simp only [beq_iff_eq] at this
    simp only [shoreOf, fin50, Nat.mod_eq_of_lt (show t < 50 by omega)]
    exact this

/-! ## Entropy vectors -/

/-- Terminals A..H and the purifier O sit at vertices 0..8. -/
def τ0 (t : T8.Terminal) : Fin 50 := ⟨t.val, by omega⟩

/-- Mask of the terminals among A..H on the true side. -/
def maskT (r : Shore T8.Terminal) : Nat :=
  T8V.enc (n := 8) (fun i => if r ⟨i.val, by omega⟩ then 1 else 0)

theorem maskT_bit (r : Shore T8.Terminal) (t : Nat) (ht : t < 8) :
    (maskT r).testBit t = r ⟨t, by omega⟩ := by
  unfold maskT; rw [T8V.enc_testBit]; simp only [ht, dite_true]
  cases r ⟨t, by omega⟩ <;> rfl

theorem maskT_lt (r : Shore T8.Terminal) : maskT r < 256 := T8V.enc_lt _

def flipT (r : Shore T8.Terminal) : Shore T8.Terminal := fun t => !r t

/-- Entropies from the 256 values with the purifier on the false side,
    extended by complementation. -/
def Sof (vals : List Nat) (r : Shore T8.Terminal) : Nat :=
  vals.getD (maskT (if r 8 then flipT r else r)) 0

def regionAt (E : Edges) (vals qs fls : List Nat) (m : Nat) : Bool :=
  regionOK E (vals.getD m 0) (qs.getD m 0) (fls.getD m 0) m

/-- The regions `16 b, ..., 16 b + 15`, checked as one kernel computation. -/
def blockOK (E : Edges) (vals qs fls : List Nat) (b : Nat) : Bool :=
  allBelow (fun i => regionAt E vals qs fls (16 * b + i)) 16

theorem blocks_ok (E : Edges) (vals qs fls : List Nat)
    (h : ∀ b, b < 16 → blockOK E vals qs fls b = true) :
    ∀ m, m < 256 → regionAt E vals qs fls m = true := by
  intro m hm
  have := T8V.allBelow_sound _ 16 (h (m / 16) (by omega)) (m % 16) (Nat.mod_lt _ (by omega))
  rwa [Nat.div_add_mod] at this

theorem cost_flip {V : Type} (g : Graph V) (s : Shore V) :
    cost g (fun v => !s v) = cost g s := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    obtain ⟨x, y, c⟩ := e
    have flipIf : ∀ a b : Bool, (if (!a) = !b then 0 else c) = (if a = b then 0 else c) := by
      intro a b; cases a <;> cases b <;> rfl
    simp only [cost, ih, flipIf]

theorem pins_iff (r : Shore T8.Terminal) (h8 : r 8 = false) (s : Shore (Fin 50)) :
    pins τ0 r s ↔ ∀ t, t < 9 → s (fin50 t) = termSide (maskT r) t := by
  have f (t : Nat) (ht : t < 9) : fin50 t = τ0 ⟨t, ht⟩ := by
    simp [fin50, τ0, Nat.mod_eq_of_lt (show t < 50 by omega)]
  have side (t : Nat) (ht : t < 9) : termSide (maskT r) t = r ⟨t, ht⟩ := by
    unfold termSide
    by_cases t8 : t < 8
    · simp [t8, maskT_bit r t t8]
    · have : t = 8 := by omega
      subst this; simp [h8]
  constructor
  · intro hp t ht; rw [f t ht, side t ht]; exact hp ⟨t, ht⟩
  · intro hs t; have := hs t.val t.isLt; rw [f _ t.isLt, side _ t.isLt] at this; exact this

theorem graph_entropy (E : Edges) (vals qs fls : List Nat) (hE : inRange E = true)
    (hreg : ∀ m, m < 256 → regionAt E vals qs fls m = true) :
    Entropy (toG E) τ0 (Sof vals) := by
  have reg (r : Shore T8.Terminal) := region_sound E _ _ _ (maskT r) hE
    (hreg _ (maskT_lt r))
  have flip8 (r : Shore T8.Terminal) (h8 : r 8 = true) : flipT r 8 = false := by
    simp [flipT, h8]
  constructor
  · intro r s hp
    cases h8 : r 8
    · simp only [Sof, h8]
      exact (reg r).1 s ((pins_iff r h8 s).1 hp)
    · simp only [Sof, h8, ite_true]
      have hp' : pins τ0 (flipT r) (fun v => !s v) := fun t => by simp [flipT, hp t]
      have := (reg (flipT r)).1 _ ((pins_iff _ (flip8 r h8) _).1 hp')
      rwa [cost_flip] at this
  · intro r
    cases h8 : r 8
    · simp only [Sof, h8]
      obtain ⟨_, hq, hc⟩ := reg r
      exact ⟨_, (pins_iff r h8 _).2 hq, hc⟩
    · simp only [Sof, h8, ite_true]
      obtain ⟨_, hq, hc⟩ := reg (flipT r)
      have hp := (pins_iff _ (flip8 r h8) _).2 hq
      refine ⟨fun v => !shoreOf _ v, fun t => ?_, by rw [cost_flip]; exact hc⟩
      have := hp t; simp only [flipT] at this
      show (!shoreOf _ (τ0 t)) = r t
      rw [this, Bool.not_not]

/-! ## Linear independence -/

theorem sumR_mul_right (a : Int) (f : Nat → Int) (n : Nat) :
    sumR (fun i => f i * a) n = sumR f n * a := by
  rw [Int.mul_comm, ← sumR_mul]; exact sumR_congr n (fun i _ => Int.mul_comm _ _)

/-- If `M A = d I` on indices below `n` and `d ≠ 0`, the rows of `M` are
    linearly independent over the integers. -/
theorem independent (n : Nat) (M A : Nat → Nat → Int) (d : Int) (hd : d ≠ 0)
    (hMA : ∀ k, k < n → ∀ i, i < n → sumR (fun j => M k j * A j i) n = if i = k then d else 0)
    (c : Nat → Int) (hc : ∀ j, j < n → sumR (fun k => c k * M k j) n = 0) :
    ∀ k, k < n → c k = 0 := by
  intro i hi
  have one : sumR (fun k => c k * sumR (fun j => M k j * A j i) n) n = c i * d := by
    rw [sumR_congr n (g := fun k => if i = k then c i * d else 0) (fun k hk => by
      rw [hMA k hk i hi]; by_cases e : i = k <;> simp [e]), sumR_single _ _ _ hi]
  have two : sumR (fun k => c k * sumR (fun j => M k j * A j i) n) n = 0 := by
    rw [sumR_congr n (g := fun k => sumR (fun j => c k * M k j * A j i) n) (fun k _ => by
      rw [← sumR_mul]; exact sumR_congr n (fun j _ => (Int.mul_assoc _ _ _).symm))]
    rw [sumR_comm (fun k j => c k * M k j * A j i)]
    rw [sumR_congr n (g := fun j => sumR (fun k => c k * M k j) n * A j i)
      (fun j _ => sumR_mul_right _ _ _)]
    rw [sumR_congr n (g := fun _ => 0) (fun j hj => by rw [hc j hj, Int.zero_mul])]
    exact sumR_zero n
  have := one.symm.trans two
  rcases Int.mul_eq_zero.1 this with e | e
  · exact e
  · exact absurd e hd

/-! ## Row checks for the rank certificate -/

def dotZ : List Int → List Int → Int
  | a :: l, b :: m => a * b + dotZ l m
  | _, _ => 0

theorem sumR_shift (f : Nat → Int) : ∀ n, sumR f (n+1) = f 0 + sumR (fun j => f (j+1)) n
  | 0 => by simp [sumR]
  | n+1 => by rw [sumR_succ, sumR_shift f n, sumR_succ]; omega

theorem dotZ_eq : ∀ (l m : List Int) (n : Nat), l.length = n → m.length = n →
    dotZ l m = sumR (fun j => l.getD j 0 * m.getD j 0) n
  | [], [], 0, _, _ => rfl
  | a :: l, b :: m, n+1, hl, hm => by
    rw [sumR_shift]
    simp only [dotZ, List.getD_cons_zero, List.getD_cons_succ]
    rw [dotZ_eq l m n (by simpa using hl) (by simpa using hm)]
  | [], _ :: _, _, hl, hm => by simp at hl hm; omega
  | _ :: _, [], _, hl, hm => by simp at hl hm; omega
  | [], [], _+1, hl, _ => by simp at hl
  | _ :: _, _ :: _, 0, hl, _ => by simp at hl

/-- Signed columns of the certificate matrix, `w` bits per entry. -/
def unpackA (w : Nat) (p : Nat) : Nat → List Int
  | 0 => []
  | n+1 => (((p % 2 ^ w : Nat) : Int) - ((2 ^ (w - 1) : Nat) : Int)) :: unpackA w (p >>> w) n

theorem unpackA_length (w p : Nat) : ∀ n, (unpackA w p n).length = n
  | 0 => rfl
  | n+1 => by simp [unpackA, unpackA_length w _ n]

/-- The 254 coordinates of a row, the regions with masks 1, ..., 254. -/
def mrow (vals : List Nat) : List Int := ((vals.drop 1).take 254).map Int.ofNat

theorem mrow_getD (vals : List Nat) (h : 255 ≤ vals.length) (j : Nat) (hj : j < 254) :
    (mrow vals).getD j 0 = ((vals.getD (j+1) 0 : Nat) : Int) := by
  simp only [mrow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
    List.getElem?_drop]
  rw [if_pos hj, show 1 + j = j + 1 by omega, List.getElem?_eq_getElem (by omega)]
  simp [List.getElem?_eq_getElem (show j + 1 < vals.length by omega)]

theorem mrow_length (vals : List Nat) (h : 255 ≤ vals.length) : (mrow vals).length = 254 := by
  simp [mrow]; omega

def rowOK (vals : List Nat) (col : Nat → List Int) (d : Int) (k : Nat) : Bool :=
  decide (255 ≤ vals.length) &&
  allBelow (fun i => dotZ (mrow vals) (col i) == if i = k then d else 0) 254

end T8F
