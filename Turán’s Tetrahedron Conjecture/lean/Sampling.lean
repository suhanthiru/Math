import Reduction

/-!
This file discharges the bookkeeping hypotheses of the direct reduction,
using seven independent samples and explicit permutations of their slots.
-/
namespace Tetrahedron
open Lean.Grind Std
variable {K V W : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

section
omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem Law.interchange (x : Law V K) (f : V → V → K) :
    x.avg (fun a => x.avg (f a)) = x.avg (fun b => x.avg (fun a => f a b)) := by
  have aux (ys : List V) :
      total (fun a => x.weight a * x.avg (f a)) ys =
      x.avg (fun b => total (fun a => x.weight a * f a b) ys) := by
    induction ys with
    | nil => simp only [total, Law.const]
    | cons a ys ih => simp only [total, Law.add, Law.smul, ih]
  exact aux x.support
end

inductive Slot where
  | a | b | c | d | e | f | g

abbrev Slots (V : Type) := Slot → V

def pack (a b c d e f g : V) : Slots V
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .e => e
  | .f => f
  | .g => g

inductive Adj where
  | ab | bc | cd | de | ef | fg

def swapSlot (i : Adj) (s : Slots V) : Slots V :=
  match i with
  | .ab => pack (s .b) (s .a) (s .c) (s .d) (s .e) (s .f) (s .g)
  | .bc => pack (s .a) (s .c) (s .b) (s .d) (s .e) (s .f) (s .g)
  | .cd => pack (s .a) (s .b) (s .d) (s .c) (s .e) (s .f) (s .g)
  | .de => pack (s .a) (s .b) (s .c) (s .e) (s .d) (s .f) (s .g)
  | .ef => pack (s .a) (s .b) (s .c) (s .d) (s .f) (s .e) (s .g)
  | .fg => pack (s .a) (s .b) (s .c) (s .d) (s .e) (s .g) (s .f)

def perm : List Adj → Slots V → Slots V
  | [], s => s
  | i :: is, s => perm is (swapSlot i s)

theorem perm_comp (p : List Adj) (v : W → V) (s : Slots W) :
    perm p (v ∘ s) = v ∘ perm p s := by
  induction p generalizing s with
  | nil => rfl
  | cons i is ih =>
    have e : swapSlot i (v ∘ s) = v ∘ swapSlot i s := by
      cases i <;> funext z <;> cases z <;> rfl
    rw [perm, perm, e, ih]

def seven (x : Law V K) (F : Slots V → K) : K :=
  x.avg fun a => x.avg fun b => x.avg fun c => x.avg fun d =>
  x.avg fun e => x.avg fun f => x.avg fun g => F (pack a b c d e f g)

namespace seven
variable (x : Law V K)

section
omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem swap (i : Adj) (F : Slots V → K) :
    seven x (fun s => F (swapSlot i s)) = seven x F := by
  cases i <;> unfold seven
  · apply Law.interchange
  · apply congrArg x.avg; funext; apply Law.interchange
  · apply congrArg x.avg; funext; apply congrArg x.avg; funext; apply Law.interchange
  · iterate 3 (apply congrArg x.avg; funext)
    apply Law.interchange
  · iterate 4 (apply congrArg x.avg; funext)
    apply Law.interchange
  · iterate 5 (apply congrArg x.avg; funext)
    apply Law.interchange

theorem exchange (p : List Adj) (F : Slots V → K) :
    seven x (fun s => F (perm p s)) = seven x F := by
  induction p with
  | nil => rfl
  | cons i is ih => exact (swap x i (fun s => F (perm is s))).trans ih

theorem const (t : K) : seven x (fun _ => t) = t := by
  simp only [seven, Law.const]

theorem add (F G : Slots V → K) :
    seven x (fun s => F s + G s) = seven x F + seven x G := by
  simp only [seven, Law.add]

theorem sub (F G : Slots V → K) :
    seven x (fun s => F s - G s) = seven x F - seven x G := by
  simp only [seven, Law.sub]

theorem smul (t : K) (F : Slots V → K) :
    seven x (fun s => t * F s) = t * seven x F := by
  simp only [seven, Law.smul]

theorem sum (ys : List W) (f : W → Slots V → K) :
    seven x (fun s => total (fun y => f y s) ys) =
    total (fun y => seven x (f y)) ys := by
  induction ys with
  | nil => simp only [total, const]
  | cons a ys ih => simp only [total, add, ih]

end

theorem strict {F : Slots V → K} (h : ∀ s, 0 < F s) : 0 < seven x F := by
  unfold seven
  iterate 7 (apply Law.strict; intro)
  apply h

theorem mono {F G : Slots V → K} (h : ∀ s, F s ≤ G s) : seven x F ≤ seven x G := by
  unfold seven
  iterate 7 (apply Law.mono; intro)
  apply h

end seven

/-- A simple 3-graph kernel is Boolean and contains no tetrahedron.
    The kernel already enforces symmetry and the diagonal condition. -/
def Good (G : Kernel V K) : Prop :=
  (∀ i j k, G.A i j k = 0 ∨ G.A i j k = 1) ∧
  (∀ i j k l, G.A i j k = 0 ∨ G.A i j l = 0 ∨
      G.A i k l = 0 ∨ G.A j k l = 0)

abbrev Array3 (V K : Type) := V → V → V → K

def pull (A : Array3 V K) (s : W → V) : Array3 W K :=
  fun i j k => A (s i) (s j) (s k)

def Kernel.induce (G : Kernel V K) (s : Slots V) : Kernel Slot K where
  A := pull G.A s
  swap i j k := G.swap (s i) (s j) (s k)
  rotate i j k := G.rotate (s i) (s j) (s k)
  diag i j := G.diag (s i) (s j)
  maxOne i j k := G.maxOne (s i) (s j) (s k)

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem induced_good (G : Kernel V K) (h : Good G) (s : Slots V) :
    Good (G.induce s) :=
  ⟨fun i j k => h.1 (s i) (s j) (s k),
   fun i j k l => h.2 (s i) (s j) (s k) (s l)⟩

/-- Ignore the unused slots by repeating the first root there. This
    allows all tests to use the same seven-by-seven-by-seven array type.
    Every score sees just the prescribed flag. -/
inductive Roots where
  | one | three | five

open Slot

def left : Roots → Slots Slot
  | .one   => pack a b c d a a a
  | .three => pack a b c d e a a
  | .five  => pack a b c d e f a

def right : Roots → Slots Slot
  | .one   => pack a e f g a a a
  | .three => pack a b c f g a a
  | .five  => pack a b c d e g a

/-- Place the unordered flags and ordered roots in canonical positions
    via a list of adjacent swaps. Each coordinate in each dot product
    is a separate term. -/
structure Gram (K : Type) [Field K] [LE K] where
  k : Roots
  order : List Adj
  score : Array3 Slot K → K
  scale : K
  valid : 0 ≤ scale

structure Test (K : Type) where
  order : List Adj
  score : Array3 Slot K → K

structure Edge (K : Type) where
  order : List Adj
  scale : K

def ordered (p : List Adj) (A : Array3 Slot K) := pull A (perm p id)

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem reorder (x : Law V K) (A : Array3 V K) (p : List Adj)
    (F : Array3 Slot K → K) :
    seven x (fun s => F (ordered p (pull A s))) =
    seven x (fun s => F (pull A s)) := by
  have h (s : Slots V) : ordered p (pull A s) = pull A (perm p s) := by
    have eq : perm p s = s ∘ perm p id := perm_comp p s id
    rw [eq]
    rfl
  simp only [h]
  exact seven.exchange x p (fun s => F (pull A s))

def Edge.value (q : Edge K) (A : Array3 Slot K) :=
  q.scale * ordered q.order A a b c

def Test.slope (q : Test K) (A : Array3 Slot K) :=
  q.score (pull (ordered q.order A) (left .three))

def Test.value (q : Test K) (A : Array3 Slot K) :=
  q.slope A * ordered q.order A a f g

def Gram.product (q : Gram K) (A : Array3 Slot K) :=
  q.score (pull A (left q.k)) * q.score (pull A (right q.k))

def Gram.value (q : Gram K) (A : Array3 Slot K) :=
  q.scale * q.product (ordered q.order A)

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem edge_mean (G : Kernel V K) (x : Law V K) (q : Edge K) :
    seven x (fun s => q.value (pull G.A s)) = q.scale * G.p x := by
  have h := reorder x G.A q.order (fun A => A a b c)
  unfold Edge.value
  rw [seven.smul, h]
  unfold seven
  simp only [pull, pack, Law.const]
  rfl

theorem test_mean (G : Kernel V K) (x : Law V K) (hm : G.TransferMax x) (q : Test K) :
    seven x (fun s => q.value (pull G.A s)) =
      G.p x * seven x (fun s => q.slope (pull G.A s)) := by
  let w := fun A => q.score (pull A (left .three))
  have hb := reorder x G.A q.order (fun A => w A * A a f g)
  have hw := reorder x G.A q.order w
  change seven x (fun s => w (ordered q.order (pull G.A s)) *
      ordered q.order (pull G.A s) a f g) =
      G.p x * seven x (fun s => w (ordered q.order (pull G.A s)))
  rw [hb, hw]
  let score := fun i j k l m => w (pull G.A (pack i j k l m i i))
  have hw' (i j k l m n o : V) :
      w (pull G.A (pack i j k l m n o)) = score i j k l m := by
    unfold score w
    have e1 : pull (pull G.A (pack i j k l m n o)) (left .three) =
        pull (pull G.A (pack i j k l m i i)) (left .three) := by
      have drop : pack i j k l m n o ∘ left .three =
          pack i j k l m i i ∘ left .three := by
        funext z; cases z <;> rfl
      change pull G.A (pack i j k l m n o ∘ left .three) =
        pull G.A (pack i j k l m i i ∘ left .three)
      rw [drop]
    rw [e1]
  have hh (i j k l m : V) :
      x.avg (fun n => x.avg (fun o => score i j k l m * G.A i n o)) =
      G.p x * score i j k l m := by
    rw [show (fun n => x.avg (fun o => score i j k l m * G.A i n o)) =
        (fun n => score i j k l m * G.co x i n) from funext
       (fun n => x.smul _ (G.A i n)), Law.smul]
    have hd := G.stationary x hm i
    change score i j k l m * G.degree x i = _
    rw [hd]
    grind
  unfold seven
  simp only [hw', Law.const]
  change x.avg (fun i => x.avg (fun j => x.avg (fun k => x.avg (fun l =>
    x.avg (fun m => x.avg (fun n => x.avg (fun o =>
      score i j k l m * G.A i n o))))))) = _
  simp only [hh]
  simp only [Law.smul]

private theorem prod_nonneg {t : K} : 0 ≤ t*t := by
  have h := OrderedRing.sq_nonneg (a := t)
  grind

omit [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
private theorem pull_again (A : Array3 V K) (s : Slots V) (u : Slots Slot) :
    pull (pull A s) u = pull A (s ∘ u) := rfl

theorem gram_mean (G : Kernel V K) (x : Law V K) (q : Gram K) :
    0 ≤ seven x (fun s => q.value (pull G.A s)) := by
  unfold Gram.value
  rw [seven.smul, reorder]
  apply OrderedRing.mul_nonneg q.valid
  unfold seven Gram.product
  cases hk : q.k with
  | one =>
    have hl (i j k l m n o : V) :
        pack i j k l m n o ∘ left .one = pack i j k l i i i := by
      funext z; cases z <;> rfl
    have hr (i j k l m n o : V) :
        pack i j k l m n o ∘ right .one = pack i m n o i i i := by
      funext z; cases z <;> rfl
    apply Law.nonneg
    intro i
    simp only [pull_again, hl, hr, Law.smul, Law.rsmul]
    exact prod_nonneg
  | three =>
    have hl (i j k l m n o : V) :
        pack i j k l m n o ∘ left .three = pack i j k l m i i := by
      funext z; cases z <;> rfl
    have hr (i j k l m n o : V) :
        pack i j k l m n o ∘ right .three = pack i j k n o i i := by
      funext z; cases z <;> rfl
    iterate 3 (apply Law.nonneg; intro)
    simp only [pull_again, hl, hr, Law.smul, Law.rsmul]
    exact prod_nonneg
  | five =>
    have hl (i j k l m n o : V) :
        pack i j k l m n o ∘ left .five = pack i j k l m n i := by
      funext z; cases z <;> rfl
    have hr (i j k l m n o : V) :
        pack i j k l m n o ∘ right .five = pack i j k l m o i := by
      funext z; cases z <;> rfl
    iterate 5 (apply Law.nonneg; intro)
    simp only [pull_again, hl, hr, Law.smul, Law.rsmul]
    exact prod_nonneg

/-- Pointwise data. Each weight can absorb the corresponding permutation,
    type, root, or Gram normalization factor. -/
structure Table (K : Type) [Field K] [LE K] where
  edges : List (Edge K)
  edge_sum : total Edge.scale edges = 1
  grams : List (Gram K)
  tests : List (Test K)

namespace Table

variable (C : Table K)

def dTerm (A : Array3 Slot K) := total (fun q => Edge.value q A) C.edges
def gTerm (A : Array3 Slot K) := total (fun q => Gram.value q A) C.grams
def bTerm (A : Array3 Slot K) := total (fun q => Test.value q A) C.tests
def wTerm (A : Array3 Slot K) := total (fun q => Test.slope q A) C.tests

/-- Pointwise inequalities. These must be established by a separate finite
    check, including coverage and relabelling if working modulo isomorphism. -/
def Valid (B : K) (extra : Array3 Slot K → K) : Prop :=
  ∀ H : Kernel Slot K, Good H →
    0 < 1 + C.wTerm H.A ∧
    C.dTerm H.A + C.gTerm H.A + C.bTerm H.A + extra H.A ≤ B * (1 + C.wTerm H.A)

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem edges_average (G : Kernel V K) (x : Law V K) :
    seven x (fun s => C.dTerm (pull G.A s)) = G.p x := by
  unfold dTerm
  rw [seven.sum x C.edges (fun q s => q.value (pull G.A s))]
  simp only [edge_mean]
  have eq : (fun q : Edge K => q.scale * G.p x) =
      (fun q : Edge K => G.p x * q.scale) := funext (fun _ => by grind)
  rw [eq, total_mul, C.edge_sum]
  grind

theorem gram_average (G : Kernel V K) (x : Law V K) :
    0 ≤ seven x (fun s => C.gTerm (pull G.A s)) := by
  unfold gTerm
  rw [seven.sum x C.grams (fun q s => q.value (pull G.A s))]
  exact total_nonneg (gram_mean G x) _

theorem signed_average (G : Kernel V K) (x : Law V K) (hm : G.TransferMax x) :
    seven x (fun s => C.bTerm (pull G.A s)) =
      G.p x * seven x (fun s => C.wTerm (pull G.A s)) := by
  unfold bTerm wTerm
  rw [seven.sum x C.tests (fun q s => q.value (pull G.A s)),
    seven.sum x C.tests (fun q s => q.slope (pull G.A s))]
  simp only [test_mean G x hm, total_mul]

/-- General version allowing a further test if its expectation is proved
    nonnegative separately. It can take negative values on individual hosts. -/
theorem bound_extra {B : K} {extra : Array3 Slot K → K}
    (check : C.Valid B extra)
    (G : Kernel V K) (good : Good G)
    (x : Law V K) (hm : G.TransferMax x)
    (h_extra : 0 ≤ seven x (fun s => extra (pull G.A s))) :
    G.p x ≤ B := by
  have h (s : Slots V) := check (G.induce s) (induced_good G good s)
  have pos : 0 < seven x (fun s => 1 + C.wTerm (pull G.A s)) :=
    seven.strict x (fun s => (h s).1)
  have h₂ :
      seven x (fun s => C.dTerm (pull G.A s) + C.gTerm (pull G.A s) +
        C.bTerm (pull G.A s) + extra (pull G.A s)) ≤
      seven x (fun s => B * (1 + C.wTerm (pull G.A s))) :=
    seven.mono x (fun s => (h s).2)
  rw [seven.add, seven.add, seven.add, C.edges_average, C.signed_average G x hm,
    seven.smul] at h₂
  have hg := C.gram_average G x
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
  rw [seven.add, seven.const] at h₂ ⊢
  grind

/-- Seven-slot certificate theorem. No sampling or stationarity hypotheses
    other than simplex maximality along positive mass transfers. -/
theorem bound {B : K} (check : C.Valid B (fun _ => 0))
    (G : Kernel V K) (good : Good G)
    (x : Law V K) (hm : G.TransferMax x) :
    G.p x ≤ B := by
  apply C.bound_extra check G good x hm
  rw [seven.const]
  grind

/-- Pointwise version with an additional signed correction to the slope.
    The sign convention is chosen for positive semidefinite tests
    of the form p times a square minus a codegree quadratic form. -/
def ValidSlope (B : K) (extra slope : Array3 Slot K → K) : Prop :=
  ∀ H : Kernel Slot K, Good H →
    0 < 1 + C.wTerm H.A - slope H.A ∧
    C.dTerm H.A + C.gTerm H.A + C.bTerm H.A + extra H.A ≤
      B * (1 + C.wTerm H.A - slope H.A)

theorem bound_slope {B : K} {extra slope : Array3 Slot K → K}
    (check : C.ValidSlope B extra slope)
    (G : Kernel V K) (good : Good G)
    (x : Law V K) (hm : G.TransferMax x)
    (h_extra : 0 ≤ seven x (fun s => extra (pull G.A s) + G.p x * slope (pull G.A s))) :
    G.p x ≤ B := by
  have h (s : Slots V) := check (G.induce s) (induced_good G good s)
  have pos : 0 < seven x (fun s => 1 + C.wTerm (pull G.A s) - slope (pull G.A s)) :=
    seven.strict x (fun s => (h s).1)
  have h₂ :
      seven x (fun s => C.dTerm (pull G.A s) + C.gTerm (pull G.A s) +
        C.bTerm (pull G.A s) + extra (pull G.A s)) ≤
      seven x (fun s => B * (1 + C.wTerm (pull G.A s) - slope (pull G.A s))) :=
    seven.mono x (fun s => (h s).2)
  rw [seven.add, seven.add, seven.add, C.edges_average, C.signed_average G x hm,
    seven.smul] at h₂
  have hg := C.gram_average G x
  rw [seven.add, seven.smul] at h_extra
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
  rw [seven.sub, seven.add, seven.const] at h₂ ⊢
  grind

end Table
end Tetrahedron

#print axioms Tetrahedron.Table.bound_extra
#print axioms Tetrahedron.Table.bound
#print axioms Tetrahedron.Table.bound_slope
