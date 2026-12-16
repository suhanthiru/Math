import Network.Ring

/-!
Extract the odd ring associated with a hole. Initially the spoke condition
permits other defects. Rotation will rule them out.
-/
namespace Network.Net

open Hue
variable {V E C : Type} {G : Net V E}

/-- R has exactly one uncolored cycle edge e. All other cycle edges
avoid the type a, and all spokes are blank or have type a. -/
structure Runs (R : G.Ring) (f : Paint E) (e : E) (a : Hue) : Prop where
  has : R.Has e
  blank : f e = none
  only : ∀ i, f (R.arc i) = none → R.arc i = e
  avoid : ∀ i, f (R.arc i) ≠ some a
  outside : ∀ i, f (R.spoke i) = none ∨ f (R.spoke i) = some a

variable {a b c : Hue} {e : E} {x y : V} {f : Paint E}

theorem Runs.make {R : G.Ring} (pf : G.Proper f)
    (pal : Tri c a b) (j : G.Join x e y)
    (mx : G.Missing f x b) (my : G.Missing f y a)
    (has : R.Has e) (h : f e = none)
    (rest : ∀ i, R.arc i = e ∨ f (R.arc i) = some a ∨ f (R.arc i) = some b) :
    Runs R f e c := by
  refine ⟨has,h,?_,?_,?_⟩
  · intro i hi
    rcases rest i with t | t | t <;> grind
  · intro i hi
    have ca := pal.1
    have cb := pal.2.1
    rcases rest i with t | t | t <;> grind
  · intro i
    cases hs : f (R.spoke i) with
    | none => exact .inl rfl
    | some t =>
      let s := R.star i
      have prevent : ∀ z, G.Missing f (R.v i) z →
          t ≠ z := fun z m eq => m _ s.r (hs.trans (congrArg some eq))
      have left : R.arc (R.prev i) = e ∨
          (f (R.arc (R.prev i)) = some a ∧ t ≠ a) ∨
          (f (R.arc (R.prev i)) = some b ∧ t ≠ b) := by
        rcases rest (R.prev i) with he | he | he
        · exact .inl he
        · exact .inr (.inl ⟨he,Proper.diff pf s.r s.l s.lr.symm hs he⟩)
        · exact .inr (.inr ⟨he,Proper.diff pf s.r s.l s.lr.symm hs he⟩)
      have right : R.arc i = e ∨ (f (R.arc i) = some a ∧ t ≠ a) ∨
          (f (R.arc i) = some b ∧ t ≠ b) := by
        rcases rest i with he | he | he
        · exact .inl he
        · exact .inr (.inl ⟨he,Proper.diff pf s.r s.m s.mr.symm hs he⟩)
        · exact .inr (.inr ⟨he,Proper.diff pf s.r s.m s.mr.symm hs he⟩)
      right
      apply congrArg some
      have sep := s.lm
      have ca := fun ha hb => s.lm (pf s.l s.m (a := a) ha hb)
      have cb := fun ha hb => s.lm (pf s.l s.m (a := b) ha hb)
      have ends : G.I (R.v i) e → t = c := by
        intro he
        rcases j.all he with h1 | h1
        · have m : G.Missing f (R.v i) b := h1.symm ▸ mx
          have tb := prevent _ m
          have nl := m _ s.l
          have nr := m _ s.m
          have cover := pal.all t
          grind
        · have m : G.Missing f (R.v i) a := h1.symm ▸ my
          have ta := prevent _ m
          have nl := m _ s.l
          have nr := m _ s.m
          have cover := pal.all t
          grind
      rcases left with he | ha | hb
      · exact ends (he ▸ s.l)
      · rcases right with he | ha' | hb'
        · exact ends (he ▸ s.m)
        · exact False.elim (ca ha.1 ha'.1)
        · exact ((pal.all t).resolve_right (fun h => h.elim ha.2 hb'.2))
      · rcases right with he | ha' | hb'
        · exact ends (he ▸ s.m)
        · exact ((pal.all t).resolve_right (fun h => h.elim ha'.2 hb.2))
        · exact False.elim (cb hb.1 hb'.1)

/-- Path edges in order. -/
structure Along (L : Chain (G.Step f a b) x y) (d : Nat → E) : Prop where
  join : ∀ i, i < L.n → G.Join (L.p i) (d i) (L.p (i+1))
  paint : ∀ i, i < L.n → f (d i) = some a ∨ f (d i) = some b

namespace Along
variable {L : Chain (G.Step f a b) x y} {d : Nat → E}

theorem exists_edges (L : Chain (G.Step f a b) x y) (e : E) : ∃ d, Along L d := by
  classical
  let d := fun i => if h : i < L.n then Classical.choose (L.step i h) else e
  refine ⟨d,?_,?_⟩
  · intro i hi
    simp only [d,dif_pos hi]
    exact (Classical.choose_spec (L.step i hi)).1
  · intro i hi
    simp only [d,dif_pos hi]
    exact (Classical.choose_spec (L.step i hi)).2

theorem even (A : Along L d) (pf : G.Proper f) (ne : x ≠ y)
    (mx : G.Missing f x b) (my : G.Missing f y a) : L.n % 2 = 0 := by
  have pos := L.pos ne
  have alt : ∀ i, i < L.n → (i % 2 = 0 → f (d i) = some a) ∧
      (i % 2 = 1 → f (d i) = some b) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have ix := (A.join _ hi).left
      rw [L.start] at ix
      exact ⟨fun _ => (A.paint _ hi).resolve_right (mx _ ix),fun h => by omega⟩
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      have left := A.join i (by omega)
      have right := A.join _ hi
      have diff : d i ≠ d (i+1) := by
        intro eq
        rw [←eq] at right
        have he := left.rev.unique right
        have absurd := L.inject _ _ (by omega) (by omega) he
        omega
      have hp := A.paint _ hi
      constructor
      · intro h0
        exact hp.resolve_right (fun hb =>
          diff (pf left.right right.left (h.2 (by omega)) hb))
      · intro h1
        exact hp.resolve_left (fun ha =>
          diff (pf left.right right.left (h.1 (by omega)) ha))
  have iy := (A.join (L.n-1) (by omega)).right
  rw [show L.n-1+1=L.n by omega,L.finish] at iy
  have bad : (L.n-1)%2 ≠ 0 :=
    fun he => my _ iy ((alt _ (by omega)).1 he)
  omega

theorem ring (A : Along L d) (pf : G.Proper f) (pal : Tri c a b)
    (j : G.Join x e y) (mx : G.Missing f x b) (my : G.Missing f y a) (h : f e = none) :
    ∃ R : G.Ring, Runs R f e c := by
  have pos := L.pos j.ne
  have even := A.even pf j.ne mx my
  let w : Wheel := ⟨L.n+1,by omega,L.n/2,by omega⟩
  let node := fun i : w.Pos => L.p i.val
  let arc := fun i : w.Pos => if i.val < L.n then d i.val else e
  have edge : ∀ i, G.Join (node i) (arc i) (node (w.next i)) := by
    intro i
    have hi : i.val < L.n+1 := i.isLt
    by_cases hh : i.val < L.n
    · have eq : (w.next i).val = i.val+1 :=
        (w.next_val i).trans (if_pos (show i.val+1 < L.n+1 by omega))
      simp only [node,arc,if_pos hh,eq]
      exact A.join _ hh
    · have il : i.val = L.n := by omega
      have eq : (w.next i).val = 0 :=
        (w.next_val i).trans (if_neg (show ¬ i.val+1 < L.n+1 by omega))
      simp only [node,arc,if_neg hh,eq,il,L.finish,L.start]
      exact j.rev
  have inj : Function.Injective node := by
    intro i k eq
    have hi : i.val < L.n+1 := i.isLt
    have hk : k.val < L.n+1 := k.isLt
    exact Fin.ext (L.inject i.val k.val (by omega) (by omega) eq)
  let R : G.Ring := ⟨w,node,arc,edge,inj⟩
  have has : R.Has e := ⟨w.last,by
    change arc w.last = e
    simp [arc,w]⟩
  refine ⟨R,Runs.make pf pal j mx my has h ?_⟩
  intro i
  change arc i = e ∨ f (arc i) = some a ∨ f (arc i) = some b
  unfold arc
  split
  next hi => exact .inr (A.paint _ hi)
  next => exact .inl rfl

end Along

namespace State
variable (S : G.State C)

theorem ring (i : C) : ∃ (R : G.Ring) (c : Hue), Runs R S.f (S.hole i) c := by
  have hole := S.uncolored i
  obtain ⟨x,y,j⟩ := S.ends hole
  obtain ⟨b,mx⟩ := missing_at_hole j.left hole
  obtain ⟨a,my⟩ := missing_at_hole j.right hole
  obtain ⟨u,iu,cu⟩ := S.other_uses hole j mx
  have ab : a ≠ b := fun he => my _ iu (he.symm ▸ cu)
  obtain ⟨L⟩ := S.connect hole j mx my
  obtain ⟨d,A⟩ := Along.exists_edges L (S.hole i)
  obtain ⟨R,h⟩ := A.ring S.proper (complete ab).rotate.rotate j mx my hole
  exact ⟨R,_,h⟩

#print axioms ring
end State
end Network.Net
