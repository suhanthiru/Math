import Network.Prepare

/-! Swaps on one edge or on a path of two edges. Two disjoint
two-color components that would free the same color at opposite ends
of a defect cannot exist. -/
namespace Network.Net
open Hue

variable {V E C : Type} {G : Net V E} {S T U : G.State C} {f g : Paint E}
  {x y z u v : V} {e d : E} {a b c : Hue} {P Q : V → Prop}

theorem Missing.transport (m : G.Missing f x a) (eq : ∀ e, G.I x e → g e = f e) :
    G.Missing g x a := fun e i h => m _ i ((eq e i).symm.trans h)

theorem Closed.transport (cl : G.Closed f a b P)
    (eq : ∀ x, P x → ∀ e, G.I x e → g e = f e) : G.Closed g a b P := by
  rintro x y px ⟨e,j,h⟩
  rw [eq x px e j.left] at h
  exact cl px ⟨_,j,h⟩

theorem Closed.flip (cl : G.Closed f a b P) : G.Closed f b a P := by
  rintro x y px ⟨e,j,h⟩
  exact cl px ⟨_,j,Or.symm h⟩

theorem Step.one (s : G.Step f a b x z) (pf : G.Proper f)
    (j : G.Join x e y) (he : f e = some a) (m : G.Missing f x b) : z = y :=
  Tip.unique (.inr m) pf s ⟨_,j,.inl he⟩

theorem Step.two (s : G.Step f a b x z) (pf : G.Proper f)
    (j : G.Join x e y) (he : f e = some a)
    (k : G.Join x d u) (hd : f d = some b) : z = y ∨ z = u := by
  obtain ⟨w,jw,h⟩ := s
  rcases h with hw | hw
  · have ew := pf j.left jw.left he hw
    subst w
    exact .inl (j.unique jw)
  · have dw := pf k.left jw.left hd hw
    subst w
    exact .inr (k.unique jw)

theorem Closed.edge (pf : G.Proper f) (j : G.Join x e y) (he : f e = some a)
    (mx : G.Missing f x b) (my : G.Missing f y b) :
    G.Closed f a b (fun v => v = x ∨ v = y) := by
  rintro v z (rfl | rfl) s
  · exact .inr (s.one pf j he mx)
  · exact .inl (s.one pf j.rev he my)

theorem Closed.pair (pf : G.Proper f) (j : G.Join x e z) (k : G.Join z d y)
    (he : f e = some a) (hd : f d = some b)
    (mx : G.Missing f x b) (my : G.Missing f y a) :
    G.Closed f a b (fun v => v = x ∨ v = z ∨ v = y) := by
  rintro v w (rfl | rfl | rfl) s
  · exact .inr (.inl (s.one pf j he mx))
  · exact (s.two pf j.rev he k hd).elim Or.inl (fun h => .inr (.inr h))
  · have s' : G.Step f b a v w := by
      obtain ⟨l,u,h⟩ := s
      exact ⟨_,u,Or.symm h⟩
    exact .inr (.inl (s'.one pf k.rev hd my))

theorem Leaf.miss (l : G.Leaf x) (i : G.I x e) (h : f e = some a) (ab : a ≠ b) :
    G.Missing f x b := by
  intro d id
  rw [l d e id i,h]
  simp [ab]

theorem State.two_changes (S : G.State C) {k : C}
    (j : G.Join x (S.hole k) y) (mx : G.Missing S.f x b) (my : G.Missing S.f y c)
    (first : G.Closed S.f a b P) (second : G.Closed S.f a c Q)
    (px : P x) (qy : Q y) (sep : ∀ t, P t → Q t → False) : False := by
  let T := S.change first
  have eq : ∀ t, Q t → ∀ w, G.I t w → T.f w = S.f w :=
    fun t qt _ i => State.change_off first i (fun pt => sep t pt qt)
  have cl : G.Closed T.f a c Q := second.transport eq
  have my' : G.Missing T.f y c := my.transport (eq _ qy)
  have mx' : G.Missing T.f x a := by simpa using State.change_miss first px mx
  let U := T.change cl
  have x' : G.Missing U.f x a :=
    mx'.transport (fun _ i => State.change_off cl i (sep x px))
  have y' : G.Missing U.f y a := by simpa [U] using State.change_miss cl qy my'
  apply U.no_fill (U.uncolored k) a
  intro t i
  rcases j.all i with rfl | rfl <;> assumption

namespace Family
variable (A : Family S) (I : C → Prop)

/-- The change from T to U is confined to rings indexed by I. -/
structure Local (T U : G.State C) : Prop where
  hole : ∀ k, ¬I k → U.hole k = T.hole k
  atVertex : ∀ x, (∀ k, I k → ¬(A.ring k).On x) → ∀ e, G.I x e → U.f e = T.f e

/-- A supporting path confines all of its vertices to the starting
point, its exterior spoke end, and positions on the indicated rings. -/
def Zone (k : C) (x : V) (t : V) :=
  t = x ∨ (A.Outside t ∧ (A.ring k).Arm x t) ∨ ∃ l, I l ∧ (A.ring l).On t

/-- Prepare just the supporting rings. The hole at x will be arranged
on the original ring separately. -/
def Offer (k : C) (x : V) (b : Hue) :=
  ¬ I k ∧ ∃ P : V → Prop, P x ∧ (∀ t, P t → A.Zone I k x t) ∧
    ∀ T : G.State C, A.Prepared T → ∃ U : G.State C,
      A.Prepared U ∧ A.Local I T U ∧
      (G.Missing U.f x b → G.Closed U.f (A.hue k) b P)

variable {A I} {k l : C} {J : C → Prop}

theorem Away.single (h : A.Away l T U) : A.Local (fun d => d = l) T U := by
  refine ⟨h.hole,?_⟩
  intro x out e i
  exact h.edge e (fun he => out l rfl ((A.ring l).has_on he i))

theorem Local.same (h : A.Local I T U) (x : V) (on' : (A.ring k).On x) (nk : ¬I k) :
    ∀ e, G.I x e → U.f e = T.f e := by
  apply h.atVertex x
  intro d id od
  exact nk (A.owner od on' ▸ id)

theorem Zone.avoids (h : A.Zone I k x z) (on' : (A.ring k).On x)
    (ne : ¬ J k) (dis : ∀ d, I d → J d → False) :
    ∀ d, J d → ¬(A.ring d).On z := by
  intro d jd od
  rcases h with rfl | ⟨out,_⟩ | ⟨l,il,ol⟩
  · exact ne (A.owner od on' ▸ jd)
  · exact out _ od
  · exact dis l il (A.owner od ol ▸ jd)

theorem Zone.sep (h : A.Zone I k x z) (g : A.Zone J k y z) (side : (A.ring k).Side x y)
    (ni : ¬I k) (nj : ¬J k) (dis : ∀ d, I d → J d → False) : False := by
  have left := h.avoids side.onL nj dis
  have right := g.avoids side.onR ni (fun d j i => dis d i j)
  rcases h with rfl | ⟨ox,hx⟩ | ⟨d,id,od⟩
  · rcases g with eq | ⟨out,_⟩ | ⟨d,jd,od⟩
    · exact side.ne eq
    · exact out _ side.onL
    · exact left d jd od
  · rcases g with rfl | ⟨_,hy⟩ | ⟨d,jd,od⟩
    · exact ox _ side.onR
    · exact side.ne (A.unique_source hx hy)
    · exact left d jd od
  · exact right d id od

theorem Offer.incompatible (o : A.Offer I k x b) (p : A.Offer J k y c)
    (side : (A.ring k).Side x y) (t : Tri (A.hue k) b c)
    (dis : ∀ d, I d → J d → False) : False := by
  obtain ⟨ni,P,px,pz,prepare⟩ := o
  obtain ⟨nj,Q,qy,qz,prep⟩ := p
  obtain ⟨B,pb,j,mx,my,_⟩ := A.initial.at_edge k side t
  obtain ⟨T,pt,lt,first⟩ := prepare B pb
  obtain ⟨U,_,lu,second⟩ := prep T pt
  have mx' : G.Missing T.f x b := mx.transport (lt.same x side.onL ni)
  have my' : G.Missing T.f y c := my.transport (lt.same y side.onR ni)
  have mx'' : G.Missing U.f x b := mx'.transport (lu.same x side.onL nj)
  have my'' : G.Missing U.f y c := my'.transport (lu.same y side.onR nj)
  have ju : G.Join x (U.hole k) y := by rw [lu.hole k nj,lt.hole k ni]; exact j
  have cl : G.Closed U.f (A.hue k) b P := (first mx').transport
    (fun z h => lu.atVertex z ((pz z h).avoids side.onL nj dis))
  exact U.two_changes ju mx'' my'' cl (second my'') px qy
    (fun z h g => (pz z h).sep (qz z g) side ni nj dis)

end Family
end Network.Net
