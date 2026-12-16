import Network.Minimum

/-!
Simple paths in two-color components. A path is recorded by a function
on a finite initial interval. Extending to a vertex already visited just
truncates the path at that vertex.
-/
namespace Network

variable {V : Type}

structure Chain (A : V → V → Prop) (x y : V) where
  n : Nat
  p : Nat → V
  start : p 0 = x
  finish : p n = y
  step : ∀ i, i < n → A (p i) (p (i+1))
  inject : ∀ i j, i ≤ n → j ≤ n → p i = p j → i = j

namespace Chain
variable {A : V → V → Prop} {x y z : V}

def trivial (A : V → V → Prop) (x : V) : Chain A x x :=
  ⟨0,fun _ => x,rfl,rfl,fun _ h => False.elim (Nat.not_lt_zero _ h),
    fun _ _ _ _ _ => by omega⟩

def On (L : Chain A x y) (v : V) := ∃ i, i ≤ L.n ∧ L.p i = v

theorem left (L : Chain A x y) : L.On x := ⟨0,Nat.zero_le _,L.start⟩
theorem right (L : Chain A x y) : L.On y := ⟨L.n,Nat.le_refl _,L.finish⟩
theorem pos (L : Chain A x y) (ne : x ≠ y) : 0 < L.n := by
  have nn : L.n ≠ 0 := fun h => ne <| L.start.symm.trans
    ((congrArg L.p h.symm).trans L.finish)
  omega

theorem extend (L : Chain A x y) (s : A y z) : Nonempty (Chain A x z) := by
  by_cases h : L.On z
  · obtain ⟨k,hk,eq⟩ := h
    exact ⟨k,L.p,L.start,eq,fun i hi => L.step i (by omega),
      fun i j hi hj => L.inject i j (by omega) (by omega)⟩
  let q := fun i => if i ≤ L.n then L.p i else z
  have before : ∀ i, i ≤ L.n → q i = L.p i := fun _ hi => if_pos hi
  have last : q (L.n+1) = z := if_neg (by omega)
  refine ⟨L.n+1,q,(before 0 (Nat.zero_le _)).trans L.start,last,?_,?_⟩
  · intro i hi
    rw [before i (by omega)]
    by_cases he : i = L.n
    · rw [he,last,L.finish]
      exact s
    · rw [before _ (by omega)]
      exact L.step _ (by omega)
  · intro i j hi hj eq
    by_cases ki : i ≤ L.n
    · rw [before i ki] at eq
      by_cases kj : j ≤ L.n
      · rw [before j kj] at eq
        exact L.inject _ _ ki kj eq
      · rw [show j = L.n+1 by omega,last] at eq
        exact False.elim (h ⟨i,ki,eq⟩)
    · rw [show i = L.n+1 by omega,last] at eq
      by_cases kj : j ≤ L.n
      · rw [before j kj] at eq
        exact False.elim (h ⟨j,kj,eq.symm⟩)
      · omega

theorem induction (L : Chain A x y) {P : V → Prop} (start : P x)
    (step : ∀ u v, P u → A u v → P v) : P y := by
  have aux : ∀ i, i ≤ L.n → P (L.p i) := by
    intro i
    induction i with
    | zero => intro; rw [L.start]; exact start
    | succ i ih => exact fun h => step _ _ (ih (by omega)) (L.step _ h)
  rw [← L.finish]
  exact aux _ (Nat.le_refl _)

end Chain

namespace Net
variable {E : Type} (G : Net V E) (f : Paint E) (a b : Hue)

def Step (x y : V) := ∃ e, G.Join x e y ∧ (f e = some a ∨ f e = some b)
def Tip (x : V) := G.Missing f x a ∨ G.Missing f x b
def Reach (x y : V) := Nonempty (Chain (G.Step f a b) x y)

variable {G f a b} {x y z v : V}

theorem Step.rev (h : G.Step f a b x y) : G.Step f a b y x := by
  obtain ⟨e,j,h⟩ := h
  exact ⟨e,j.rev,h⟩

theorem Reach.self (G : Net V E) (f : Paint E) (a b : Hue) (x : V) :
    G.Reach f a b x x := ⟨Chain.trivial _ _⟩

theorem Reach.more (h : G.Reach f a b x y) (s : G.Step f a b y z) :
    G.Reach f a b x z := by
  obtain ⟨L⟩ := h
  exact L.extend s

theorem Tip.unique (h : G.Tip f a b x) (pf : G.Proper f)
    (s : G.Step f a b x y) (t : G.Step f a b x z) : y = z := by
  obtain ⟨d,j,hj⟩ := s
  obtain ⟨e,k,hk⟩ := t
  have de : d = e := by
    rcases h with h | h
    · exact pf j.left k.left (hj.resolve_left (h d j.left)) (hk.resolve_left (h e k.left))
    · exact pf j.left k.left (hj.resolve_right (h d j.left)) (hk.resolve_right (h e k.left))
  subst e
  exact k.unique j

theorem Step.only_two (pf : G.Proper f) (s : G.Step f a b x y) (t : G.Step f a b x z)
    (u : G.Step f a b x v) (ne : y ≠ z) : v = y ∨ v = z := by
  obtain ⟨d,j,hj⟩ := s
  obtain ⟨e,k,hk⟩ := t
  obtain ⟨w,l,hl⟩ := u
  have de : d ≠ e := by
    rintro rfl
    exact ne (k.unique j)
  have m : w = d ∨ w = e := by
    have h1 := fun hc hd => @pf x d w a j.left l.left hc hd
    have h2 := fun hc hd => @pf x d w b j.left l.left hc hd
    have h3 := fun hc hd => @pf x e w a k.left l.left hc hd
    have h4 := fun hc hd => @pf x e w b k.left l.left hc hd
    have h5 := fun hc hd => @pf x d e a j.left k.left hc hd
    have h6 := fun hc hd => @pf x d e b j.left k.left hc hd
    grind
  rcases m with rfl | rfl
  · exact .inl (j.unique l)
  · exact .inr (k.unique l)

theorem path_closed (pf : G.Proper f) (L : Chain (G.Step f a b) x y)
    (hx : G.Tip f a b x) (hy : G.Tip f a b y) (ne : x ≠ y)
    (hz : L.On z) (s : G.Step f a b z v) : L.On v := by
  obtain ⟨i,hi,rfl⟩ := hz
  have hn := L.pos ne
  by_cases h0 : i = 0
  · subst i
    have h : G.Tip f a b (L.p 0) := L.start.symm ▸ hx
    exact ⟨1,hn,h.unique pf (L.step 0 hn) s⟩
  by_cases hl : i = L.n
  · subst i
    have h : G.Tip f a b (L.p L.n) := L.finish.symm ▸ hy
    have e := L.step (L.n-1) (by omega)
    rw [show L.n-1+1=L.n by omega] at e
    exact ⟨L.n-1,by omega,h.unique pf e.rev s⟩
  have e := L.step (i-1) (by omega)
  rw [show i-1+1=i by omega] at e
  have d := L.step i (by omega)
  have diff : L.p (i-1) ≠ L.p (i+1) :=
    fun eq => (show i-1 ≠ i+1 by omega) (L.inject _ _ (by omega) (by omega) eq)
  rcases Step.only_two pf e.rev d s diff with h | h
  · exact ⟨i-1,by omega,h.symm⟩
  · exact ⟨i+1,by omega,h.symm⟩

theorem two_tips (pf : G.Proper f) (xy : G.Reach f a b x y)
    (xz : G.Reach f a b x z) (hx : G.Tip f a b x) (hy : G.Tip f a b y)
    (hz : G.Tip f a b z) (ne : x ≠ y) : z = x ∨ z = y := by
  obtain ⟨L⟩ := xy
  obtain ⟨M⟩ := xz
  have inside := M.induction (P := L.On) L.left
    (fun _ _ hv s => path_closed pf L hx hy ne hv s)
  obtain ⟨i,hi,rfl⟩ := inside
  by_cases h0 : i = 0
  · exact .inl ((congrArg L.p h0).trans L.start)
  by_cases hl : i = L.n
  · exact .inr ((congrArg L.p hl).trans L.finish)
  have e := L.step (i-1) (by omega)
  rw [show i-1+1=i by omega] at e
  have eq := hz.unique pf e.rev (L.step i (by omega))
  have bad := L.inject _ _ (by omega) (by omega) eq
  omega

end Net
end Network
