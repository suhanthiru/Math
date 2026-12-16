import Network

/-!
Counting by finite lists using the Lean standard library only. In particular
the list of all Tait colorings is obtained from a list covering the edges.
-/
namespace Removable

def tot {X : Type} (xs : List X) (f : X → Int) := (xs.map f).sum
variable {X Y : Type}

@[simp] theorem tot_nil (f : X → Int) : tot [] f = 0 := rfl
@[simp] theorem tot_cons (x : X) (xs : List X) (f : X → Int) :
    tot (x::xs) f = f x + tot xs f := by simp [tot]

theorem tot_add (xs : List X) (f g : X → Int) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [tot_cons, ih]; omega

theorem tot_zero (xs : List X) {f : X → Int} (h : ∀ x ∈ xs, f x = 0) : tot xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [tot_cons,h.1,ih h.2,Int.zero_add]

theorem tot_pos (xs : List X) {f : X → Int} (h : ∀ x ∈ xs, 0 < f x)
    (ne : xs ≠ []) : 0 < tot xs f := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [tot_cons]
    have ha := h.1
    by_cases e : xs = []
    · simp [e, ha]
    have ht := ih h.2 e
    omega

theorem tot_swap (xs : List X) (ys : List Y) (f : X → Y → Int) :
    tot xs (fun a => tot ys (f a)) = tot ys (fun b => tot xs (fun a => f a b)) := by
  induction xs with
  | nil => simp [tot_zero]
  | cons a xs ih => simp only [tot_cons,tot_add,ih]

open Classical in
theorem tot_erase {y : Y} {ys : List Y} (f : Y → Int) (h : y ∈ ys) :
    tot ys f = f y + tot (ys.erase y) f := by
  induction ys with
  | nil => contradiction
  | cons a ys ih =>
    by_cases e : a = y
    · subst a; simp
    have hy := (List.mem_cons.mp h).resolve_left (Ne.symm e)
    rw [List.erase_cons_tail (by simpa using e),tot_cons,tot_cons,ih hy]
    omega

theorem tot_bij (xs : List X) (ys : List Y) (f : X → Y) (g : Y → Int)
    (dx : xs.Nodup) (dy : ys.Nodup) (inj : ∀ a b, f a = f b → a = b)
    (bij : ∀ y, y ∈ ys ↔ ∃ x ∈ xs, f x = y) :
    tot xs (fun x => g (f x)) = tot ys g := by
  classical
  induction xs generalizing ys with
  | nil =>
    symm
    apply tot_zero
    intro y hy
    obtain ⟨x,hx,_⟩ := (bij y).mp hy
    contradiction
  | cons a xs ih =>
    have nd := List.nodup_cons.mp dx
    have hfa : f a ∈ ys := (bij _).mpr ⟨a,List.mem_cons_self,rfl⟩
    rw [tot_erase g hfa,tot_cons]
    refine congrArg (fun t => g (f a) + t)
      (ih (ys.erase (f a)) nd.2 (dy.erase _) ?_)
    intro y
    rw [dy.mem_erase_iff,bij]
    constructor
    · rintro ⟨ne,x,hx,rfl⟩
      have xne : x ≠ a := fun t => ne (congrArg f t)
      exact ⟨x,(List.mem_cons.mp hx).resolve_left xne,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      have xne : f x ≠ f a := fun t => nd.1 ((inj x a t) ▸ hx)
      exact ⟨xne,x,List.mem_cons_of_mem a hx,rfl⟩

theorem tot_cancel (xs : List X) (f : X → X) (g : X → Int) (dx : xs.Nodup)
    (inv : ∀ a, f (f a) = a) (cl : ∀ a ∈ xs, f a ∈ xs)
    (neg : ∀ a ∈ xs, g (f a) = - g a) : tot xs g = 0 := by
  have bi : ∀ y, y ∈ xs ↔ ∃ x ∈ xs, f x = y := by
    intro y
    constructor
    · intro h; exact ⟨f y,cl y h,inv y⟩
    · rintro ⟨x,hx,rfl⟩; exact cl x hx
  have inj : ∀ a b, f a = f b → a = b := by
    intro a b h
    exact (inv a).symm.trans ((congrArg f h).trans (inv b))
  have h0 : tot xs (fun x => g (f x) + g x) = 0 := by
    apply tot_zero
    intro x hx; rw [neg x hx]; omega
  rw [tot_add,tot_bij xs xs f g dx dx inj bi] at h0
  omega

theorem listify {P : X → Prop} (l : List X) (h : ∀ x, P x → x ∈ l) :
    ∃ k : List X, k.Nodup ∧ ∀ x, x ∈ k ↔ P x := by
  classical
  induction l generalizing P with
  | nil =>
    refine ⟨[],List.nodup_nil,fun x => ⟨fun m => by contradiction, h x⟩⟩
  | cons a l ih =>
    obtain ⟨k,nd,mem⟩ := ih (P:=fun x => P x ∧ x ≠ a)
      (fun x hx => (List.mem_cons.mp (h x hx.1)).resolve_left hx.2)
    by_cases pa : P a
    · refine ⟨a::k,List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
      · simp [mem]
      · intro x
        rw [List.mem_cons,mem]
        by_cases e : x = a
        · subst x; simp [pa]
        · simp [e]
    · refine ⟨k,nd,fun x => ?_⟩
      rw [mem]
      exact ⟨And.left,fun hx => ⟨hx,fun e => pa (e ▸ hx)⟩⟩

def hues := [Hue.red,Hue.green,Hue.blue]
theorem mem_hues (a : Hue) : a ∈ hues := by cases a <;> simp [hues]

theorem cover_assignments (l : List X) :
    ∃ k : List (X → Hue), ∀ f : X → Hue, ∃ g ∈ k, ∀ x ∈ l, g x = f x := by
  classical
  induction l with
  | nil => exact ⟨[fun _ => .red], fun _ => ⟨_,List.mem_cons_self,by simp⟩⟩
  | cons a l ih =>
    obtain ⟨k, hk⟩ := ih
    let put (g : X → Hue) (b : Hue) := fun x => if x = a then b else g x
    refine ⟨k.flatMap (fun g => hues.map (put g)),?_⟩
    intro f
    obtain ⟨g,hg,hgf⟩ := hk f
    refine ⟨put g (f a),List.mem_flatMap.mpr
      ⟨g,hg,List.mem_map.mpr ⟨f a,mem_hues _,rfl⟩⟩,?_⟩
    intro x hx
    by_cases e : x = a
    · simp [put,e]
    · simp [put,e,hgf x ((List.mem_cons.mp hx).resolve_left e)]

theorem Cubic.color_list {V E : Type} (G : Cubic V E) (finite : ∃ l : List E, ∀ x, x ∈ l) :
    ∃ k : List (E → Hue), k.Nodup ∧ ∀ f, f ∈ k ↔ G.Tait f := by
  obtain ⟨l,hl⟩ := finite
  obtain ⟨k,hk⟩ := cover_assignments l
  refine listify k ?_
  intro f _
  obtain ⟨g,hg,eq⟩ := hk f
  have eq' : g = f := funext (fun i => eq i (hl i))
  exact eq' ▸ hg

end Removable
