import Network.Long

/-! The six-edge interchange excludes two consecutive contacts whose
images are consecutive on the other defect cycle. This extra local
rule needs neither a type order nor lower bounds on cycle lengths. -/
namespace Network.Net
open Hue
variable {V E C : Type} {G : Net V E} {S T : G.State C} {f : Paint E}
    {x y z w u v r s : V} {i j d e h m : E} {a b : Hue} {k l : C}

theorem Closed.hexagon (pf : G.Proper f)
    (xz : G.Join x i z) (zu : G.Join z j u) (uv : G.Join u d v)
    (vw : G.Join v e w) (wy : G.Join w h y) (yx : G.Join y m x)
    (ci : f i = some a) (cj : f j = some b) (cd : f d = some a)
    (ce : f e = some b) (ch : f h = some a) (cm : f m = some b) :
    G.Closed f a b (Six x z u v w y) := by
  intro p q hp step
  unfold Six at *
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · have := step.two pf xz ci yx.rev cm
    grind
  · have := step.two pf xz.rev ci zu cj
    grind
  · have := step.two pf uv cd zu.rev cj
    grind
  · have := step.two pf uv.rev cd vw ce
    grind
  · have := step.two pf wy ch vw.rev ce
    grind
  · have := step.two pf wy.rev ch yx cm
    grind

theorem Ring.Side.other {R : G.Ring} (p : R.Side x y) : ∃ r, R.Side x r ∧ r ≠ y := by
  obtain ⟨t,rfl⟩ := p.onL
  by_cases ne : R.v (R.next t) = y
  · subst y
    refine ⟨R.v (R.prev t),⟨_, R.incoming t,_,rfl⟩,?_⟩
    intro h
    exact R.nx2 t (by simpa using (congrArg R.next (R.inj h)).symm)
  · exact ⟨_,R.side t,ne⟩

/-- After the interchange, the spoke is colored with a color
still missing at the other end of the defect. It is now a side. -/
theorem Runs.follows {R : G.Ring} (run : Runs R S.f (S.hole k) a)
    (gap : G.Join x (S.hole k) r) (miss : G.Missing S.f r b)
    (j : G.Join x e z) (f : S.f e = some b) : R.On z := by
  have s := run.gap_side gap
  apply (Ring.to_side run s.onL j _).onR
  intro eq
  have ab := Option.some.inj (eq.symm.trans f)
  exact not_missing.mpr (run.type_used s.onR) (ab.symm ▸ miss)

namespace Family
variable {A : Family S}

/-- A pair of shared centers between different cycles cannot be
consecutive along both of them. -/
theorem six_cycle (xy : (A.ring k).Side x y) (uv : (A.ring l).Side u v)
    (xz : (A.ring k).Arm x z) (uz : (A.ring l).Arm u z)
    (yw : (A.ring k).Arm y w) (vw : (A.ring l).Arm v w) (kl : k ≠ l) : False := by
  have no : ∀ p, (A.ring k).On p → (A.ring l).On p → False :=
    fun _ h j => kl (A.owner h j)
  have xu : x ≠ u := fun eq => no _ xy.onL (eq.symm ▸ uv.onL)
  have yv : y ≠ v := fun eq => no _ xy.onR (eq.symm ▸ uv.onR)
  have oz := A.shared_out xz uz xu
  have ow := A.shared_out yw vw yv
  have ab := A.diff_type xz uz xu
  obtain ⟨r,xr,ry⟩ := xy.other
  obtain ⟨s,us,sv⟩ := uv.other
  obtain ⟨W,pw,jr',mx',mr',_⟩ := A.initial.at_edge k xr (complete ab).flip
  obtain ⟨T,pt,js,mu,ms,off⟩ := pw.at_edge l us (complete ab.symm).flip
  have jr : G.Join x (T.hole k) r := by
    rw [off.hole k kl]
    exact jr'
  have mx := off.missing kl xr.onL mx'
  have mr := off.missing kl xr.onR mr'
  obtain ⟨i,ai⟩ := xz.adj
  obtain ⟨j,aj⟩ := uz.adj
  obtain ⟨e,ae⟩ := vw.adj
  obtain ⟨h,ah⟩ := yw.adj
  obtain ⟨m,am,hm⟩ := xy
  obtain ⟨d,ad,hd⟩ := uv
  have cy := xr.rev.neighbor y ry (pt.runs k) jr.rev (complete ab) mx
    (show (A.ring k).Side x y from ⟨m,am,hm⟩) am
  have cv := us.rev.neighbor v sv (pt.runs l) js.rev (complete ab.symm) mu
    (show (A.ring l).Side u v from ⟨d,ad,hd⟩) ad
  have ci := xz.hue (pt.runs k) ai
  have cj := uz.hue (pt.runs l) aj
  have cl := Closed.hexagon T.proper ai aj.rev ad ae ah.rev am.rev ci cj cv
    (vw.hue (pt.runs l) ae) (yw.hue (pt.runs k) ah) cy
  have nr : ¬ Six x z u v w y r := by
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact xr.ne rfl
    · exact oz k xr.onR
    · exact no _ xr.onR us.onL
    · exact no _ xr.onR vw.1
    · exact ow k xr.onR
    · exact ry rfl
  have ns : ¬ Six x z u v w y s := by
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact no _ xr.onL us.onR
    · exact oz l us.onR
    · exact us.ne rfl
    · exact sv rfl
    · exact ow l us.onR
    · exact no _ yw.1 us.onR
  obtain ⟨B⟩ := (T.change cl).family
  apply kl
  apply B.owner (x := z)
  · apply (B.runs k).follows (b := A.hue l) jr
      (mr.transport (fun _ h => State.change_off cl h nr)) ai
    rw [State.change_at cl ai.left (.inl rfl),ci]
    simp
  · apply (B.runs l).follows (b := A.hue k) js
      (ms.transport (fun _ h => State.change_off cl h ns)) aj
    rw [State.change_at cl aj.left (.inr (.inr (.inl rfl))),cj]
    simp

#print axioms six_cycle
end Family
end Network.Net
