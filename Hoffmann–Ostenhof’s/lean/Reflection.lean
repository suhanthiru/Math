import ReflectionTable
/- The three potentially exposed positions are 0,a,a+b, with cyclic
gaps a ≤ b ≤ c. The finite check proves a support constraint. -/
namespace Removable
namespace Reflection

def allowed (n a b : Nat) : Prop :=
  5 ≤ n ∧ n ≤ 12 ∧ 1 ≤ a ∧ a ≤ b ∧ a+2*b ≤ n ∧
  ¬(n = 9 ∧ a = 3 ∧ b = 3) ∧ ¬(n = 11 ∧ a = 3 ∧ b = 4) ∧
  ¬(n = 12 ∧ a = 4 ∧ b = 4)

instance (n a b : Nat) : Decidable (allowed n a b) := by unfold allowed; infer_instance

def exceptions (a b : Nat) : List Nat := [0,a,a+b]

def cache : Array (Array (Array (Array Int))) :=
  ((List.range 13).map fun n =>
    (weightsText.getD n #[]).map (fun row => row.map (Data.decode n))).toArray

def weights (n a b : Nat) : Weight :=
  let arr := ((cache.getD n #[]).getD a #[]).getD b #[]
  fun i m => if i ∈ exceptions a b then 0 else arr.getD (i*2^n + m) 0

def pattern (n a b : Nat) (h : Nat → Hue) : Bool :=
  let c := n-a-b
  let paired (k d : Nat) := (List.range (d+n%2)).all (fun j => decide (h (k+j) = h (k+n-j)))
  let i := n/2-b
  let j := n/2-c
  let k := n/2-a
  decide (2*c ≤ n) &&
    (if 2*c = n then (List.range n).all fun t => decide (h t = h (n-t))
     else paired 0 i && paired a j && paired (a+b) k &&
       (decide (n%2 = 1) || (decide (h i = h (a+j)) && decide (h i = h (a+b+k)))))

def reflects (n a b : Nat) (f : Nat → Hue) : Bool := pattern n a b (fun i => f (i%n))

def verify (n a b : Nat) : Bool :=
  let W := weights n a b
  (words n).all fun l =>
    let f := fun j => l.getD j Hue.red
    let z := score n W f
    decide (f (n-1) = f 0) || (decide (0 ≤ z) && (decide (0 < z) || reflects n a b f))

theorem complete :
    (List.range 13).all (fun n => (List.range 5).all (fun a =>
       (List.range 7).all (fun b => !decide (allowed n a b) || verify n a b))) = true := by
  native_decide

theorem bound {n a b : Nat} (h : allowed n a b) {w : Nat → Hue} (ok : proper n w) :
    0 ≤ score n (weights n a b) w ∧
      (0 < score n (weights n a b) w ∨ reflects n a b w = true) := by
  have hn : 0 < n ∧ n < 13 ∧ a < 5 ∧ b < 7 := by unfold allowed at h; omega
  have c := List.all_eq_true.mp complete n (List.mem_range.mpr hn.2.1)
  have d := List.all_eq_true.mp c a (List.mem_range.mpr hn.2.2.1)
  have e := List.all_eq_true.mp d b (List.mem_range.mpr hn.2.2.2)
  have test : verify n a b = true := by simpa [h] using e
  have linear : ∀ i, i+1 < n → w i ≠ w (i+1) := by
    intro i hi
    simpa [nxt,Nat.mod_eq_of_lt hi] using ok i (by omega)
  let u := fun i => ((List.range n).map w).getD i Hue.red
  have hu : ∀ i < n, u i = w i := by
    intro i hi
    simp [u,List.getD_eq_getElem?_getD,List.getElem?_range hi]
  have final : u (n-1) ≠ u 0 := by
    rw [hu (n-1) (by omega),hu 0 hn.1]
    simpa [nxt,Nat.sub_add_cancel hn.1] using ok (n-1) (by omega)
  have he : reflects n a b u = reflects n a b w :=
    congrArg (pattern n a b) (funext (fun i => hu (i%n) (Nat.mod_lt i hn.1)))
  have q := List.all_eq_true.mp test _ (words_cover n w linear)
  change (decide (u (n-1) = u 0) ||
         (decide (0 ≤ score n (weights n a b) u) &&
           (decide (0 < score n (weights n a b) u) || reflects n a b u))) = true at q
  rw [score_eq _ hu, he] at q
  simpa [final] using q

private theorem each_zero {X : Type} (l : List X) {f : X → Int}
    (h : ∀ i ∈ l, 0 ≤ f i) (z : tot l f = 0) : ∀ i ∈ l, f i = 0 := by
  classical
  have nn : ∀ s : List X, (∀ x ∈ s, 0 ≤ f x) → 0 ≤ tot s f := by
    intro s
    induction s with
    | nil => simp
    | cons a s ih =>
      intro h
      have l := h a (by simp)
      have r := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      rw [tot_cons]; omega
  intro i hi
  rw [tot_erase f hi] at z
  have ha := h i hi
  have hb := nn (l.erase i) (fun j hj => h j (List.mem_of_mem_erase hj))
  omega

end Reflection
namespace Cubic
open Reflection
variable {V E : Type} (G : Cubic V E)

theorem reflected {n a b : Nat} (h : allowed n a b) {e : Nat → E} (r : G.Ring n e)
    (finite : ∃ l : List E, ∀ x, x ∈ l)
    (P : (E → Hue) → Prop) (good : ∀ f, P f → G.Tait f)
    (cl : ∀ j f, P f → P (G.swap j f))
    (avoid : ∀ i < n, i ∉ exceptions a b → ∀ f, P f →
      ¬ G.Access f (f (e i)) (G.l (e i)) (G.r (e i))) :
    ∀ f, P f → reflects n a b (f ∘ e) = true := by
  classical
  obtain ⟨all,_,mem⟩ := G.color_list finite
  obtain ⟨xs,nd,hxs⟩ := listify (P:=P) all (fun f p => (mem f).mpr (good f p))
  let W := weights n a b
  have zero : ∀ i ∈ List.range n, tot xs (fun f => term n W (f ∘ e) i) = 0 := by
    intro i hi
    by_cases ignore : i ∈ exceptions a b
    · apply tot_zero; intro f _; simp [term,W,weights,ignore]
    have lo := List.mem_range.mp hi
    refine tot_cancel xs (G.swap (e i)) _ nd (G.swap_twice (e i))
      (fun f hf => (hxs _).mpr (cl _ f ((hxs _).mp hf))) ?_
    intro f hf
    have p := (hxs f).mp hf
    exact G.term_swap r W lo (good _ p) (avoid i lo ignore f p)
  have total : tot xs (fun f => score n W (f ∘ e)) = 0 := by
    unfold score
    rw [tot_swap xs (List.range n) (fun f => term n W (f ∘ e))]
    exact tot_zero _ zero
  have each := Reflection.each_zero xs
    (fun f hf => (bound h (G.ring_proper r (good f ((hxs _).mp hf)))).1) total
  intro f hf
  refine (bound h (G.ring_proper r (good f hf))).2.resolve_left ?_
  have q : score n (weights n a b) (f ∘ e) = 0 := each f ((hxs _).mpr hf)
  rw [q]
  exact Int.lt_irrefl _

theorem reflected_white {n a b : Nat} (h : allowed n a b) {e : Nat → E} (r : G.Ring n e)
    (finite : ∃ l : List E, ∀ x, x ∈ l)
    (avoid : ∀ i < n, i ∉ exceptions a b → ¬ G.White (e i)) :
    ∀ f, G.Tait f → reflects n a b (f ∘ e) = true :=
  G.reflected h r finite G.Tait (fun _ t => t) (fun j _ t => G.swap_tait j t)
    (fun i hi out _ t acc => avoid i hi out (G.white_of_access t _ acc))

#print axioms reflected_white
end Cubic
end Removable
