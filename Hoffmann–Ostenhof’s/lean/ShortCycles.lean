import Weights
namespace Removable
namespace Data

/-- Native finite check for the count bound. Positions checks a separate table. -/
theorem through_thirteen :
    (List.range 14).all (fun n => decide (n < 2) || passed n) = true := by
  native_decide

theorem checked {n a b : Nat} (lo : 2 ≤ n) (hi : n ≤ 13) (ha : a < n) (hb : b < n) :
    certificate n (weights n a b) = true := by
  have hc := List.all_eq_true.mp through_thirteen n (List.mem_range.mpr (by omega))
  have h : passed n = true := by simpa [Nat.not_lt.mpr lo] using hc
  exact List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_range.mpr ha))
    b (List.mem_range.mpr hb)

end Data
namespace Cubic
variable {V E : Type} (G : Cubic V E)

/-- Within any nonempty swap-closed collection of Tait colorings, there
is an odd-boundary witness at an edge of the ring, away from one specified
position for even n, or away from two specified positions for odd n. -/
theorem short_hit {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 13)
    {e : Nat → E} (r : G.Ring n e)
    (finite : ∃ l : List E, ∀ x, x ∈ l)
    (P : (E → Hue) → Prop) (good : ∀ f, P f → G.Tait f) (ne : ∃ f, P f)
    (cl : ∀ j f, P f → P (G.swap j f))
    {a b : Nat} (ha : a < n) (hb : b < n) :
    ∃ i < n, i ≠ a ∧ (n%2 ≠ 0 → i ≠ b) ∧ ∃ f, P f ∧
      G.Access f (f (e i)) (G.l (e i)) (G.r (e i)) := by
  obtain ⟨i,ii,avoid,rest⟩ := G.hit (by omega) r finite P good ne cl
    _ _ (Data.skips n a b) (Data.checked lo hi ha hb)
  refine ⟨i,ii,?_,?_,rest⟩
  · intro eq; subst i; simp [Data.exceptions] at avoid; split at avoid <;> simp_all
  · intro odd eq; subst i; simp [Data.exceptions,odd] at avoid

theorem short_avoid {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 13)
    {e : Nat → E} (r : G.Ring n e) (finite : ∃ l : List E, ∀ x, x ∈ l)
    (ne : ∃ f, G.Tait f) {a b : Nat} (ha : a < n) (hb : b < n) :
    ∃ i < n, i ≠ a ∧ (n%2 ≠ 0 → i ≠ b) ∧ G.White (e i) := by
  obtain ⟨i,ii,na,nb,f,t,acc⟩ := G.short_hit lo hi r finite G.Tait
    (fun _ t => t) ne (fun j _ t => G.swap_tait j t) ha hb
  exact ⟨i,ii,na,nb,G.white_of_access t _ acc⟩

/-- The short-cycle theorem for finite loopless cubic multigraphs. For
a cycle the edge list is injective on [0,n), giving distinct white edges.
White is defined directly by conservation in the Klein four group. -/
theorem short_cycle {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 13)
    {e : Nat → E} (r : G.Ring n e)
    (inj : ∀ i < n, ∀ j < n, e i = e j → i = j)
    (finite : ∃ l : List E, ∀ x, x ∈ l)
    (ne : ∃ f, G.Tait f) :
    ∃ i < n, ∃ j < n, e i ≠ e j ∧ G.White (e i) ∧ G.White (e j) ∧
      (n%2 ≠ 0 → ∃ k < n, e k ≠ e i ∧ e k ≠ e j ∧ G.White (e k)) := by
  have zero : 0 < n := by omega
  obtain ⟨i,ii,_,_,wi⟩ := G.short_avoid lo hi r finite ne zero zero
  obtain ⟨j,jj,ji,_,wj⟩ := G.short_avoid lo hi r finite ne ii ii
  refine ⟨i,ii,j,jj,fun h => ji (inj j jj i ii h.symm),wi,wj,?_⟩
  intro odd
  obtain ⟨k,kk,ki,kj,wk⟩ := G.short_avoid lo hi r finite ne ii jj
  exact ⟨k,kk,fun h => ki (inj k kk i ii h),fun h => kj odd (inj k kk j jj h),wk⟩

#print axioms Cubic.short_cycle
end Cubic
end Removable

