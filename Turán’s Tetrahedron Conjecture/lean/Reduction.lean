import Init

/-!
Finite conditional-expectation reduction for seven-slot tetrahedron certificates.
Uses only Lean 4.24.0 core. There is no numerical approximation.
The final theorem is conditional on sampling identities and per-host bounds.
-/

namespace Tetrahedron

open Lean.Grind Std
universe u

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
variable {α : Type u}

/-- A sum with a list indexing the summands. Repeated indices contribute
    repeatedly, so the same formalism can handle multiplicities. -/
def total (f : α → K) : List α → K
  | [] => 0
  | a :: xs => f a + total f xs

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem total_add (f g : α → K) (xs : List α) :
    total (fun a => f a + g a) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons a xs ih => simp only [total, ih]; grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem total_mul (t : K) (f : α → K) (xs : List α) :
    total (fun a => t * f a) xs = t * total f xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons a xs ih => simp only [total, ih]; grind

theorem total_nonneg {f : α → K} (h : ∀ a, 0 ≤ f a) (xs : List α) :
    0 ≤ total f xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons a xs ih =>
    have ha := h a
    rw [total]
    grind

/-- The index type is the support. Points of zero mass are discarded.
    No assumption on signs is made for functions integrated against a law. -/
structure Law (α K : Type) [Field K] [LE K] [LT K] where
  support : List α
  weight : α → K
  pos : ∀ a, 0 < weight a
  norm : total weight support = 1

variable {V R H : Type}

def Law.avg (x : Law V K) (f : V → K) : K :=
  total (fun a => x.weight a * f a) x.support

namespace Law

variable (x : Law V K)

section
omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem const (t : K) : x.avg (fun _ => t) = t := by
  unfold avg
  rw [show (fun a => x.weight a * t) = (fun a => t * x.weight a) from
    funext (fun _ => by grind), total_mul, x.norm]
  grind

theorem add (f g : V → K) :
    x.avg (fun a => f a + g a) = x.avg f + x.avg g := by
  unfold avg
  rw [show (fun a => x.weight a * (f a + g a)) =
    (fun a => x.weight a * f a + x.weight a * g a) from
    funext (fun _ => by grind), total_add]

theorem smul (t : K) (f : V → K) :
    x.avg (fun a => t * f a) = t * x.avg f := by
  unfold avg
  rw [show (fun a => x.weight a * (t * f a)) =
    (fun a => t * (x.weight a * f a)) from
    funext (fun _ => by grind), total_mul]

theorem rsmul (t : K) (f : V → K) :
    x.avg (fun a => f a * t) = x.avg f * t := by
  rw [show (fun a => f a * t) = (fun a => t * f a) from
    funext (fun _ => by grind), smul]
  grind

theorem sub (f g : V → K) :
    x.avg (fun a => f a - g a) = x.avg f - x.avg g := by
  rw [show (fun a => f a - g a) = (fun a => f a + (-1) * g a) from
    funext (fun _ => by grind), add, smul]
  grind

end

theorem nonneg {f : V → K} (h : ∀ a, 0 ≤ f a) : 0 ≤ x.avg f := by
  apply total_nonneg
  intro a
  have ha := x.pos a
  exact OrderedRing.mul_nonneg (by grind) (h a)

theorem mono {f g : V → K} (h : ∀ a, f a ≤ g a) : x.avg f ≤ x.avg g := by
  have hp : 0 ≤ x.avg (fun a => g a - f a) :=
    x.nonneg (fun a => OrderedAdd.sub_nonneg_iff.mpr (h a))
  rw [sub] at hp
  exact OrderedAdd.sub_nonneg_iff.mp hp

theorem strict {f : V → K} (h : ∀ a, 0 < f a) : 0 < x.avg f := by
  have hs : x.support ≠ [] := by
    intro hn
    have h1 := x.norm
    rw [hn, total] at h1
    grind
  unfold avg
  cases hx : x.support with
  | nil => contradiction
  | cons a xs =>
    have hp (b : V) := OrderedRing.mul_pos (x.pos b) (h b)
    have ha := hp a
    have ht := total_nonneg (f := fun b => x.weight b * f b)
      (fun b => by have := hp b; grind) xs
    rw [total]
    grind

end Law

/-- Edge indicators are symmetric, vanish on a repeated index, and
    are bounded above by one. The proof also works for signed kernels. -/
structure Kernel (V K : Type) [Field K] [LE K] where
  A : V → V → V → K
  swap : ∀ i j k, A i j k = A i k j
  rotate : ∀ i j k, A i j k = A j k i
  diag : ∀ i j, A i j j = 0
  maxOne : ∀ i j k, A i j k ≤ 1

namespace Kernel

variable (G : Kernel V K) (x : Law V K)

def co (i j : V) : K := x.avg (G.A i j)
def degree (i : V) : K := x.avg (G.co x i)
def p : K := x.avg (G.degree x)

/-- Evaluation against the original law after moving mass t from i to j. -/
def move (i j : V) (t : K) (f : V → K) := x.avg f + t * (f j - f i)
def newDegree (i j : V) (t : K) (v : V) : K :=
  move x i j t (fun r => move x i j t (G.A v r))
def newP (i j : V) (t : K) : K := move x i j t (G.newDegree x i j t)

/-- This is the one-directional transfer consequence of simplex maximality. -/
def TransferMax : Prop :=
  ∀ i j t, 0 < t → t ≤ x.weight i → G.newP x i j t ≤ G.p x

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem co_comm (i j : V) : G.co x i j = G.co x j i := by
  unfold co
  have e : G.A i j = G.A j i := funext (fun k =>
    (G.rotate i j k).trans (G.swap j k i))
  rw [e]

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem co_diag (i : V) : G.co x i i = 0 := by
  have e : G.A i i = (fun _ => 0) := funext (fun k =>
    (G.rotate i i k).trans ((G.rotate i k i).trans (G.diag k i)))
  unfold co
  rw [e, Law.const]

theorem co_le (i j : V) : G.co x i j ≤ 1 := by
  have h := x.mono (f := G.A i j) (g := fun _ => 1) (G.maxOne i j)
  rw [Law.const] at h
  exact h

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem move_degree (i j : V) (t : K) (v : V) :
    G.newDegree x i j t v = G.degree x v
      + (2*t) * (G.co x j v - G.co x i v) - (2*t*t) * G.A i j v := by
  have e (z : V) : (fun r => G.A v r z) = G.A v z :=
    funext (fun r => G.swap v r z)
  unfold newDegree move
  change x.avg (fun r => G.co x v r + t * (G.A v r j - G.A v r i)) +
    t * ((G.co x v j + t * (G.A v j j - G.A v j i))
      - (G.co x v i + t * (G.A v i j - G.A v i i))) = _
  rw [Law.add, Law.smul, Law.sub, e i, e j, G.diag, G.diag, G.swap v j i,
    G.rotate v i j, G.co_comm x j v, G.co_comm x i v]
  unfold degree co
  grind

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem move_density (i j : V) (t : K) :
    G.newP x i j t = G.p x + 3*t * (G.degree x j - G.degree x i)
      - 6*t*t * G.co x i j := by
  have e : G.newDegree x i j t = (fun v => G.degree x v
      + (2*t) * (G.co x j v - G.co x i v) - (2*t*t) * G.A i j v) :=
    funext (G.move_degree x i j t)
  have hii : G.A i j i = 0 := (G.rotate i j i).trans (G.diag j i)
  unfold newP move
  rw [e]
  dsimp only
  rw [Law.sub, Law.add, Law.smul, Law.sub, Law.smul,
    G.co_diag, G.co_diag, G.co_comm x j i, G.diag, hii]
  unfold p degree co
  grind

private theorem transfer_order (d b w : K) (hw : 0 < w) (hb : b ≤ 1)
    (h : ∀ t, 0 < t → t ≤ w → (3*t)*d - (6*t*t)*b ≤ 0) : d ≤ 0 := by
  apply Classical.byContradiction
  intro hn
  have hd := LinearOrder.lt_of_not_le hn
  have h4 : (4 : K) ≠ 0 := by grind
  have h₁ := Field.inv_mul_cancel h4
  have h₂ : d/4 * 4 = d := by grind
  have small : ∃ t : K, 0 < t ∧ t ≤ w ∧ 2*t < d := by
    by_cases h' : d/4 ≤ w
    · exact ⟨d/4, by grind, h', by grind⟩
    · exact ⟨w, hw, by grind, by grind⟩
  obtain ⟨t, ht, htw, htd⟩ := small
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2*t by grind)
  have h₄ := OrderedRing.mul_pos (show 0 < 3*t by grind)
    (show 0 < d - (2*t)*b by grind)
  have := h t ht htw
  grind

theorem stationary (hm : G.TransferMax x) (i : V) : G.degree x i = G.p x := by
  have hd (a b : V) : G.degree x b - G.degree x a ≤ 0 := by
    apply transfer_order _ _ _ (x.pos a) (G.co_le x a b)
    intro t ht hta
    have h := hm a b t ht hta
    rw [G.move_density] at h
    grind
  have e : G.degree x = fun _ => G.degree x i := by
    apply funext
    intro j
    have := hd i j
    have := hd j i
    grind
  unfold p
  exact ((congrArg x.avg e).trans (x.const _)).symm

end Kernel

/-- One scalar coordinate of a Gram product. The root sample can include
    a choice of automorphism or partition, provided both factors use it.
    The extensions share only the conditioning sample. -/
structure Coordinate (K : Type) [Field K] [LE K] [LT K] where
  Root : Type
  Ext : Type
  root : Law Root K
  extension : Root → Law Ext K
  score : Root → Ext → K
  scale : K
  nonneg : 0 ≤ scale

def Coordinate.value (q : Coordinate K) : K :=
  q.scale * q.root.avg (fun r => (q.extension r).avg (fun u =>
    (q.extension r).avg (fun v => q.score r u * q.score r v)))

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem iid_square (y : Law V K) (f : V → K) :
    y.avg (fun a => y.avg (fun b => f a * f b)) = (y.avg f)^2 := by
  have e (a : V) := y.smul (f a) f
  simp only [e, Law.rsmul]
  grind

theorem gram_nonneg (qs : List (Coordinate K)) : 0 ≤ total Coordinate.value qs := by
  apply total_nonneg
  intro q
  apply OrderedRing.mul_nonneg q.nonneg
  apply Law.nonneg
  intro r
  rw [iid_square]
  exact OrderedRing.sq_nonneg

/-- The two complementary slots are averaged independently from the law x.
    The five-slot sample r may include the choice of distinguished root.
    There is no bound or sign restriction on c. -/
theorem signed_test (G : Kernel V K) (x : Law V K) (hm : G.TransferMax x)
    (y : Law R K) (root : R → V) (c : R → K) :
    y.avg (fun r => x.avg (fun i => x.avg (fun j =>
      c r * G.A (root r) i j))) = G.p x * y.avg c := by
  have h (r : R) :
      x.avg (fun i => x.avg (fun j => c r * G.A (root r) i j)) =
      c r * G.p x := by
    simp only [Law.smul]
    exact congrArg (c r * ·) (G.stationary x hm (root r))
  simp only [h, Law.rsmul]
  grind

/-- Edge term d, total Gram term g, signed edge term b, signed slope
    correction w. The host check is in cross-multiplied form.

    The four hypotheses beginning with sample_ are the bookkeeping
    identities between the host table and the sampling experiment.
    In particular sample_b specifies the full conditional sampling rule,
    without postulating the signed stationarity identity. -/
theorem direct_ratio (G : Kernel V K) (x : Law V K) (hm : G.TransferMax x)
    (y : Law R K) (root : R → V) (c : R → K) (qs : List (Coordinate K))
    (hosts : Law H K) (d g b w : H → K) (B : K)
    (sample_d : hosts.avg d = G.p x)
    (sample_g : hosts.avg g = total Coordinate.value qs)
    (sample_b : hosts.avg b = y.avg (fun r => x.avg (fun i => x.avg (fun j =>
      c r * G.A (root r) i j))))
    (sample_w : hosts.avg w = y.avg c)
    (positive : ∀ h, 0 < 1 + w h)
    (bound : ∀ h, d h + g h + b h ≤ B * (1 + w h)) :
    G.p x ≤ B := by
  have pos : 0 < hosts.avg (fun h => 1 + w h) := hosts.strict positive
  rw [Law.add, Law.const, sample_w] at pos
  have avg_bound := hosts.mono (f := fun h => d h + g h + b h)
    (g := fun h => B * (1 + w h)) bound
  rw [Law.add, Law.add, Law.smul, Law.add, Law.const, sample_d, sample_g,
    sample_b, sample_w, signed_test G x hm] at avg_bound
  have gram := gram_nonneg qs
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
  grind

end Tetrahedron

#print axioms Tetrahedron.direct_ratio
