import Std

/-!
Arithmetic of the cycle-extension theorem. Values in this file are rational.
At the threshold t, p is the probability of a score below 1+t and s is
the total deficit on low edges. mu = k * delta. No integration, graph
representation, separation theorem or claim about actual probabilities is
assumed to have been formalized here.
-/
namespace Rim

set_option maxHeartbeats 1200000

/-- The cap on short gaps and the total price imply basic constants. -/
theorem normalize (C D k delta : Rat)
    (hk : 1 ≤ k) (hd : 0 ≤ delta) (hc : 0 ≤ C)
    (size : 16 * k * delta = 2-k)
    (price : D ≤ delta * C) (fail : 1 < 2*D) :
    16*delta ≤ 1 ∧ 8 < C := by
  have e := Rat.mul_le_mul_of_nonneg_right hk hd
  have a : 16*delta ≤ 1 := by grind
  have b := Rat.mul_le_mul_of_nonneg_right a hc
  grind

/-- Four disjoint long gaps cannot fit. -/
theorem fourGaps (C t : Rat) (h : C > 8) (ht : t < 1)
    (g : 4*(C/2 - 1 - t) < C) : False := by grind

/-- s < g/16 by endpoint counting, where g is the number of long gaps. -/
theorem small (p k mu s g : Rat) (hk : k < 2)
    (size : 16*mu = 2-k) (price : 2*s < p)
    (cap : p ≤ k*s+g*mu) : 16*s < g := by
  apply Classical.byContradiction
  intro h
  have h1 : g ≤ 16*s := by grind
  have h2 : 0 ≤ 2-k := by grind
  have z := Rat.mul_le_mul_of_nonneg_left h1 h2
  have y : g*(16*mu) = g*(2-k) := congrArg (fun x => g*x) size
  grind

theorem manyGaps (s delta D : Rat) (hs : 16*s < 3)
    (hd : 16*delta ≤ 1) (h : D ≤ 4*delta+s)
    (bad : 1 < 2*D) : False := by grind

theorem threshold (k s mu p t w : Rat)
    (h : 1 ≤ k) (hs : 16*s < 1) (size : 16*mu = 2-k)
    (ht : 0 ≤ t) (cap : p ≤ k*s+mu)
    (mass : (1-p)*t < w) : 8*p ≤ 1 ∧ 7*t < 8*w := by
  have aux := Rat.mul_le_mul_of_nonneg_left (show 16*s ≤ 1 by grind)
    (show 0 ≤ k by grind)
  have b : 8*p ≤ 1 := by grind
  have z := Rat.mul_le_mul_of_nonneg_right b ht
  grind

/-- Usable tag price after losing low tags and the crossing pairs. -/
theorem usable (W k s mu D t w : Rat)
    (hk : 1 ≤ k) (hs : 16*s ≤ 1)
    (hsize : 16*mu = 2-k) (hw : w = 2*D-1)
    (ht : 0 ≤ t) (hm : 7*t ≤ 8*w)
    (lost : 1-k*(1-D)-k*s*t-mu ≤ W) :
    7*(2-k)/16 + 3*k*w/7 ≤ W := by
  have hk0 : 0 ≤ k := by grind
  have a := Rat.mul_le_mul_of_nonneg_right hs ht
  have b := Rat.mul_le_mul_of_nonneg_left a hk0
  have c := Rat.mul_le_mul_of_nonneg_left hm hk0
  have z : k*w = k*(2*D-1) := congrArg (fun z => k*z) hw
  grind

def tail (H t : Rat) : Rat := min 2 (max 0 (H-(2+t)))

theorem realPair (H J t L : Rat) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (ht : 0 ≤ t) (hL : 1 ≤ L) (arc : H+J ≤ L+1+t) :
    tail H t + tail J t ≤ L-1 := by
  unfold tail
  grind

theorem auxiliaryPair (H J t L : Rat) (ht : 0 ≤ t)
    (hL : 5 ≤ 2*L) (arc : H+J ≤ 2*L+t) :
    3*(tail H t + tail J t) ≤ 4*(L-1) := by
  unfold tail
  grind

/-- T is the mean of the sum over both endpoints. The bound named
  'layers' is the integral estimate, expressed before substitution. -/
theorem layersContradict (T k mu t W w : Rat)
    (hk : 1 ≤ k) (hk' : k < 2) (size : 16*mu = 2-k)
    (hw : 0 < w) (hw' : w ≤ 1) (ht : 7*t ≤ 8*w)
    (price : 7*(2-k)/16 + 3*k*w/7 ≤ W)
    (layers : 4*W-8*mu*(3+t) ≤ T)
    (upper : 3*T ≤ 4*w) : False := by
  have a := Rat.mul_le_mul_of_nonneg_left ht (show 0 ≤ mu by grind)
  have b : (16*mu)*w = (2-k)*w := congrArg (fun z => z*w) size
  have c := Rat.mul_le_mul_of_nonneg_left hw' (show 0 ≤ 2-k by grind)
  have d := Rat.mul_le_mul_of_nonneg_right hk (show 0 ≤ w by grind)
  grind

/-- Put the inequalities together. The two geometric inputs are 'lost'
and 'layers'. The score and its upper tail estimate are also hypotheses. -/
theorem score (T k mu t s p W w D L : Rat)
    (hk : 1 ≤ k) (hk' : k < 2) (size : 16*mu = 2-k)
    (ht : 0 ≤ t) (hs : 16*s < 1)
    (hD : D ≤ 1) (hw : w = 2*D-1)
    (hL : 1 ≤ L) (cap : p ≤ k*s+mu)
    (mass : 1+(1-p)*t ≤ L)
    (lost : 1-k*(1-D)-k*s*t-mu ≤ W)
    (layers : 4*W-8*mu*(3+t) ≤ T)
    (upper : 3*T ≤ 4*(L-1)) : 2*D ≤ L := by
  apply Classical.byContradiction
  intro h
  have a := threshold k s mu p t w hk hs size ht cap (by grind)
  have b := usable W k s mu D t w hk (by grind) size hw ht (by grind) lost
  exact layersContradict T k mu t W w hk hk' size (by grind) (by grind)
    (by grind) b layers (by grind)

#print axioms score
#print axioms realPair
#print axioms auxiliaryPair
end Rim
