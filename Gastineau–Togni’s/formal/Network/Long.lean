import Network.Spacing

/-! Prepare a color on a cycle edge while avoiding both endpoints of the
edge, then support a five-edge interchange between two other rings. -/
namespace Network.Net
open Hue

variable {V E C : Type} {G : Net V E} {f : Paint E} {S T : G.State C}
  {R : G.Ring} {A : Family S} {k : C} {P : V → Prop} {a b c : Hue}
  {x y u v z w : V} {e d i j h : E}

theorem Ring.far_arc (R : G.Ring) (big : 5 ≤ R.n) (p : R.Pos) :
    ¬ G.I (R.v p) (R.arc (R.next (R.next p))) ∧
    ¬ G.I (R.v (R.next p)) (R.arc (R.next (R.next p))) := by
  constructor
  · intro i
    have eq := (R.two_arcs i).resolve_left (R.nx2 p)
    exact R.nx3 big p ((congrArg R.next eq).trans (R.np _))
  · intro i
    have eq := (R.two_arcs i).resolve_left (R.next_ne (R.next p))
    exact R.nx2 p (eq.trans (R.pn _))

theorem Ring.Side.far (s : R.Side x y) (big : 5 ≤ R.n) :
    ∃ p, ¬G.I x (R.arc p) ∧ ¬G.I y (R.arc p) := by
  obtain ⟨p,h⟩ := s.locate
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,R.far_arc big p⟩
  · exact ⟨_,(R.far_arc big p).symm⟩

theorem Step.flip (s : G.Step f a b x y) : G.Step f b a x y := by
  obtain ⟨e,j,m⟩ := s
  exact ⟨_,j,Or.symm m⟩

def Six (u z x y w v p : V) := p = u ∨ p = z ∨ p = x ∨ p = y ∨ p = w ∨ p = v

theorem Closed.five (pf : G.Proper f) (uz : G.Join u i z) (zx : G.Join z d x)
    (xy : G.Join x e y) (yw : G.Join y h w) (wv : G.Join w j v)
    (ci : f i = some b) (cd : f d = some a) (ce : f e = some b)
    (ch : f h = some a) (cj : f j = some b)
    (mu : G.Missing f u a) (mv : G.Missing f v a) :
    G.Closed f a b (Six u z x y w v) := by
  intro p q hp s
  unfold Six at *
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inl (s.flip.one pf uz ci mu))
  · have hh := s.two pf zx cd uz.rev ci
    grind
  · have hh := s.two pf zx.rev cd xy ce
    grind
  · have hh := s.two pf yw ch xy.rev ce
    grind
  · have hh := s.two pf yw.rev ch wv cj
    grind
  · have hh := s.flip.one pf wv.rev cj mv
    grind

namespace Family

def Interacts (A : Family S) (k : C) := ∃ x l, A.Direct k x l ∨ A.Shared k x l

/-- An isolated triangular ring needs no length bound. -/
def Long (A : Family S) := ∀ k, A.Interacts k → 5 ≤ (A.ring k).n

theorem prepare_middle (big : 5 ≤ (A.ring k).n) (s : (A.ring k).Side x y)
    (j : G.Join x e y) (diff : A.hue k ≠ b) :
    ∃ T : G.State C, A.Prepared T ∧ T.f e = some b ∧
      ¬G.I x (T.hole k) ∧ ¬G.I y (T.hole k) := by
  obtain ⟨p,nx,ny⟩ := s.far big
  obtain ⟨T,pt,eq,_,_⟩ := A.initial.rotate k p
  have hx : ¬G.I x (T.hole k) := eq.symm ▸ nx
  have hy : ¬G.I y (T.hole k) := eq.symm ▸ ny
  have ne : e ≠ T.hole k := fun he => hx (he ▸ j.left)
  obtain ⟨c,col,ca⟩ := s.colored (pt.runs k) j ne
  by_cases he : c = b
  · exact ⟨T,pt,he ▸ col,hx,hy⟩
  · obtain ⟨U,pu,hole,act,_⟩ := pt.flipped k (show Tri (A.hue k) c b from ⟨ca.symm,diff,he⟩)
    refine ⟨U,pu,?_,by rw [hole]; exact hx,by rw [hole]; exact hy⟩
    rw [act x s.onL _ j.left,col]
    simp

theorem Prepared.unchanged_type (pt : A.Prepared T) (k : C)
    (cl : G.Closed T.f a b P) (B : Family (T.change cl))
    (outside : ∀ p, G.I p (T.hole k) → ¬ P p) : B.hue k = A.hue k := by
  obtain ⟨u,v,j⟩ := T.ends (T.uncolored k)
  obtain ⟨t,diff⟩ := another (A.hue k)
  have tri := complete diff
  have hu := fun e (i : G.I u e) => State.change_off cl i (outside u j.left)
  have hv := fun e (i : G.I v e) => State.change_off cl i (outside v j.right)
  rcases (pt.runs k).orders tri j with ⟨mu,mv⟩ | ⟨mu,mv⟩
  · exact (B.runs k).identify j tri (mu.transport hu) (mv.transport hv)
  · exact (B.runs k).identify j tri.flip (mu.transport hu) (mv.transport hv)

/-- Repeated lower color at two adjacent shared positions. If the two
supporting cycles differ, both can be promoted in one interchange. -/
theorem promote (long : A.Long) {l m : C} (ne : l ≠ m)
    (s : (A.ring k).Side x y) (p : A.Shared k x l) (q : A.Shared k y m) :
    ∃ (U : G.State C) (B : Family U), B.hue l = A.hue k ∧ B.hue m = A.hue k ∧
      G.Pinned S.f U.f ∧ ∀ d, d ≠ l → d ≠ m → B.hue d = A.hue d := by
  have big := long k ⟨x,l,.inr p⟩
  have col := p.same_adj s q
  have kl := p.diff
  have km := q.diff
  have ab := p.hue
  have am := q.hue
  obtain ⟨z,u,hx,hu,xu⟩ := p
  obtain ⟨w,v,hy,hv,yv⟩ := q
  obtain ⟨e,xy,member⟩ := s
  have ss : (A.ring k).Side x y := ⟨e,xy,member⟩
  obtain ⟨i,uz⟩ := hu.adj
  obtain ⟨d,xz⟩ := hx.adj
  obtain ⟨h,yw⟩ := hy.adj
  obtain ⟨j,vw⟩ := hv.adj
  obtain ⟨W,pw,middle,nx,ny⟩ := prepare_middle big ss xy ab
  obtain ⟨D,pd,iu,mu,lmove⟩ := pw.at_position l hu.1 ab.symm
  obtain ⟨T,pt,iv,mv,mmove⟩ := pd.at_position m hv.1 am.symm
  have iu' : G.I u (T.hole l) := by rw [mmove.hole l ne]; exact iu
  have mu' := mmove.missing ne hu.1 mu
  have ce : T.f e = some (A.hue l) :=
    (mmove.localEq km hx.1 xy.left).trans ((lmove.localEq kl hx.1 xy.left).trans middle)
  have cj : T.f j = some (A.hue l) :=
    (hv.hue (pt.runs m) vw).trans (congrArg some col.symm)
  have cl := Closed.five T.proper uz xz.rev xy yw vw.rev (hu.hue (pt.runs l) uz)
    (hx.hue (pt.runs k) xz) ce (hy.hue (pt.runs k) yw) cj mu' mv
  obtain ⟨B,stable⟩ := pt.changed cl
  have left := pt.new_hue l cl B ab (.inr rfl) iu' (.inl rfl) (by simpa using mu')
  have right := pt.new_hue m cl B ab (.inr col.symm) iv
    (show Six u z x y w v v by simp [Six]) (by rw [←col,swap_right]; exact mv)
  refine ⟨_,B,by simpa using left,by rw [right,←col,swap_right],?_,?_⟩
  · apply pt.pin_change
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact hu.not_leaf
    · exact xz.middle uz xu
    · exact hx.not_leaf
    · exact hy.not_leaf
    · exact yw.middle vw yv
    · exact hv.not_leaf
  intro r rl rm
  apply pt.unchanged_type r cl B
  intro t it ht
  have on' := (A.ring r).has_on (pt.runs r).has it
  have kx : ¬ G.I x (T.hole k) := by rw [mmove.hole _ km,lmove.hole _ kl]; exact nx
  have ky : ¬ G.I y (T.hole k) := by rw [mmove.hole _ km,lmove.hole _ kl]; exact ny
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rl (A.owner on' hu.1)
  · exact A.shared_out hx hu xu r on'
  · exact kx (A.owner on' hx.1 ▸ it)
  · exact ky (A.owner on' hy.1 ▸ it)
  · exact A.shared_out hy hv yv r on'
  · exact rm (A.owner on' hv.1)

#print axioms promote
end Family
end Network.Net
