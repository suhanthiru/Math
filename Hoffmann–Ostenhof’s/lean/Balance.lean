import Totals

/-! The conditional sign cancellation and the graph-independent checker. -/
namespace Removable

abbrev Weight := Nat → Nat → Int
def prev (n i : Nat) := (i+n-1)%n
def nxt (n i : Nat) := (i+1)%n

def mask (n : Nat) (w : Nat → Hue) (i : Nat) : Nat :=
  ((List.range n).map (fun j => if w j = w i then 2^j else 0)).sum

def term (n : Nat) (W : Weight) (w : Nat → Hue) (i : Nat) : Int :=
  if w (prev n i) = w (nxt n i) then W i (mask n w i)
  else -(W i (mask n w i))

def score (n : Nat) (W : Weight) (w : Nat → Hue) := tot (List.range n) (term n W w)

def words : Nat → List (List Hue)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w =>
      (hues.filter fun a => decide (w.head? ≠ some a)).map fun a => a::w

def proper (n : Nat) (w : Nat → Hue) := ∀ i < n, w i ≠ w (nxt n i)

def certificate (n : Nat) (W : Weight) : Bool :=
  (words n).all fun l =>
    let w := fun i => l.getD i Hue.red
    decide (w (n-1) = w 0) || decide (0 < score n W w)

theorem words_cover (n : Nat) (w : Nat → Hue) (ok : ∀ i, i+1 < n → w i ≠ w (i+1)) :
    (List.range n).map w ∈ words n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    have h := ih (w ∘ Nat.succ) (fun i hi => ok (i+1) (by omega))
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,words]
    refine List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr
      ⟨w 0,List.mem_filter.mpr ⟨mem_hues _,decide_eq_true ?_⟩,rfl⟩⟩
    cases n with
    | zero => simp
    | succ m =>
      have ne := ok 0 (by omega)
      simp [List.range_succ_eq_map,Function.comp,Ne.symm ne]

theorem score_eq {n : Nat} (W : Weight) {w w' : Nat → Hue}
    (eq : ∀ i < n, w i = w' i) : score n W w = score n W w' := by
  unfold score tot
  congr 1
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  have hp : n > 0 := by omega
  have m : mask n w i = mask n w' i := by
    unfold mask
    congr 1
    apply List.map_congr_left
    intro j hj; rw [eq j (List.mem_range.mp hj),eq i h]
  unfold term
  rw [eq (prev n i) (Nat.mod_lt _ hp),eq (nxt n i) (Nat.mod_lt _ hp),m]

theorem certificate_pos {n : Nat} {W : Weight} (pos : 0 < n)
    (h : certificate n W = true) {w : Nat → Hue} (ok : proper n w) : 0 < score n W w := by
  have hn : ∀ i, i+1 < n → w i ≠ w (i+1) := by
    intro i hi
    have t := ok i (by omega)
    simpa [nxt,Nat.mod_eq_of_lt hi] using t
  let u := fun i => ((List.range n).map w).getD i Hue.red
  have hu : ∀ i < n, u i = w i := by
    intro i hi
    simp [u,List.getD_eq_getElem?_getD,List.getElem?_range hi]
  have final : u (n-1) ≠ u 0 := by
    rw [hu (n-1) (by omega),hu 0 pos]
    have last := ok (n-1) (by omega)
    simpa [nxt, Nat.sub_add_cancel pos] using last
  have r := List.all_eq_true.mp h _ (words_cover n w hn)
  change (decide (u (n-1) = u 0) || decide (0 < score n W u)) = true at r
  rw [score_eq W hu] at r
  simpa [final] using r

namespace Cubic
variable {V E : Type} (G : Cubic V E)

/-- The hypotheses used of a cyclically indexed list of edges. A given
cycle has them, including the two-edge cycle on a parallel pair. -/
def Ring (n : Nat) (e : Nat → E) :=
  ∀ i < n, G.Flanks (e i) (e (prev n i)) (e (nxt n i))

theorem ring_proper {n : Nat} {e : Nat → E} (r : G.Ring n e)
    {f : E → Hue} (t : G.Tait f) : proper n (f ∘ e) := by
  intro i hi
  obtain ⟨_,ne,⟨_,jr⟩|⟨jl,_⟩⟩ := r i hi
  · exact G.color_ne t (Or.inr rfl) jr (Ne.symm ne)
  · exact G.color_ne t (Or.inl rfl) jl (Ne.symm ne)

theorem term_swap {n : Nat} {e : Nat → E} (r : G.Ring n e)
    (W : Weight) {i : Nat} (hi : i < n) {f : E → Hue} (t : G.Tait f)
    (h : ¬ G.Access f (f (e i)) (G.l (e i)) (G.r (e i))) :
    term n W (G.swap (e i) f ∘ e) i = -term n W (f ∘ e) i := by
  have m : mask n (G.swap (e i) f ∘ e) i = mask n (f ∘ e) i := by
    unfold mask
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply,G.swap_fixed,G.swap_mask]
  have opp := G.swap_opp t h (r i hi)
  unfold term
  rw [m]
  simp only [Function.comp_apply,opp]
  by_cases b : f (e (prev n i)) = f (e (nxt n i)) <;> simp [b]

/-- For any nonempty collection of Tait colorings closed under these swaps,
a positive weight certificate gives a witness away from the excluded indices.
No assumptions on girth or connectivity of the ambient graph are used. -/
theorem hit {n : Nat} (pos : 0 < n) {e : Nat → E} (r : G.Ring n e)
    (finite : ∃ l : List E, ∀ x, x ∈ l)
    (P : (E → Hue) → Prop) (good : ∀ f, P f → G.Tait f) (ne : ∃ f, P f)
    (cl : ∀ j f, P f → P (G.swap j f))
    (avoid : List Nat) (W : Weight) (skip : ∀ i ∈ avoid, ∀ m, W i m = 0)
    (cert : certificate n W = true) :
    ∃ i < n, i ∉ avoid ∧ ∃ f, P f ∧
      G.Access f (f (e i)) (G.l (e i)) (G.r (e i)) := by
  classical
  obtain ⟨all,_,mem⟩ := G.color_list finite
  obtain ⟨xs,nd,hxs⟩ := listify (P:=P) all (fun f p => (mem f).mpr (good f p))
  have nonempty : xs ≠ [] := by
    obtain ⟨f,hf⟩ := ne
    have m := (hxs f).mpr hf
    intro emp
    rw [emp] at m
    contradiction
  have plus : 0 < tot xs (fun f => score n W (f ∘ e)) :=
    tot_pos xs (fun f hf =>
      certificate_pos pos cert (G.ring_proper r (good _ ((hxs _).mp hf)))) nonempty
  unfold score at plus
  rw [tot_swap xs (List.range n) (fun f => term n W (f ∘ e))] at plus
  apply Classical.byContradiction
  intro bad
  have zero : ∀ i ∈ List.range n, tot xs (fun f => term n W (f ∘ e) i) = 0 := by
    intro i hi
    by_cases ignore : i ∈ avoid
    · apply tot_zero; intro f _; simp [term,skip i ignore]
    have lo := List.mem_range.mp hi
    refine tot_cancel xs (G.swap (e i)) _ nd (G.swap_twice (e i))
      (fun f hf => (hxs _).mpr (cl _ f ((hxs _).mp hf))) ?_
    intro f hf
    have p := (hxs f).mp hf
    exact G.term_swap r W lo (good _ p) (fun a => bad ⟨i,lo,ignore,f,p,a⟩)
  have eq := tot_zero (List.range n) zero
  exact (Int.ne_of_gt plus) eq

theorem removable {n : Nat} (pos : 0 < n) {e : Nat → E} (r : G.Ring n e)
    (finite : ∃ l : List E, ∀ x, x ∈ l) (ne : ∃ f, G.Tait f)
    (avoid : List Nat) (W : Weight) (skip : ∀ i ∈ avoid, ∀ m, W i m = 0)
    (cert : certificate n W = true) :
    ∃ i < n, i ∉ avoid ∧ G.White (e i) := by
  obtain ⟨i,hi,h,f,t,p⟩ := G.hit pos r finite G.Tait (fun _ t => t) ne
    (fun j _ t => G.swap_tait j t) avoid W skip cert
  exact ⟨i,hi,h,G.white_of_access t _ p⟩

end Cubic
end Removable
