import Network.Tripod

/-! An exposed triangle with equally colored attachments. This is the
only kind of triangle contraction needed in the formal proof. -/
namespace Network.Net
variable {V E : Type} (G : Net V E)

structure Triangle where
  x : V
  y : V
  z : V
  a : E
  b : E
  c : E
  p : E
  q : E
  r : E
  u : V
  v : V
  w : V
  yz : G.Join y a z
  zx : G.Join z b x
  xy : G.Join x c y
  xs : G.Star x b c p
  ys : G.Star y c a q
  zs : G.Star z a b r
  xu : G.Join x p u
  yv : G.Join y q v
  zw : G.Join z r w
  separate : u ≠ v ∧ u ≠ w ∧ v ≠ w

variable {G} {e : E} {s t : V}

theorem Join.interior (j : G.Join s e t) {R : V → Prop} (a : R s) (b : R t) :
    G.Interior R e := by
  intro x i
  rcases j.all i with rfl | rfl <;> assumption

theorem Join.apart {d : E} (j : G.Join s e t) (k : G.Join s d t) (ne : e ≠ d) : False :=
  ne (j.same k)

theorem Join.diff {d : E} {z : V} (j : G.Join s e t) (k : G.Join s d z)
    (ne : e ≠ d) : t ≠ z := by
  intro h
  subst z
  exact j.apart k ne

theorem Join.disjoint {d : E} {u v : V} (j : G.Join s e t) (k : G.Join u d v)
    (h : s ≠ u) (i : t ≠ u) : e ≠ d := by
  rintro rfl
  exact (j.all k.left).elim h.symm i.symm

namespace Triangle
variable (T : G.Triangle)

def region (s : V) := s = T.x ∨ s = T.y ∨ s = T.z

theorem xR : T.region T.x := .inl rfl
theorem yR : T.region T.y := .inr (.inl rfl)
theorem zR : T.region T.z := .inr (.inr rfl)
theorem uO : ¬T.region T.u := by
  rintro (h|h|h)
  · exact T.xu.ne h.symm
  · exact T.xy.diff T.xu T.xs.mr h.symm
  · exact T.zx.rev.diff T.xu T.xs.lr h.symm
theorem vO : ¬T.region T.v := by
  rintro (h|h|h)
  · exact T.xy.rev.diff T.yv T.ys.lr h.symm
  · exact T.yv.ne h.symm
  · exact T.yz.diff T.yv T.ys.mr h.symm
theorem wO : ¬T.region T.w := by
  rintro (h|h|h)
  · exact T.zx.diff T.zw T.zs.mr h.symm
  · exact T.yz.rev.diff T.zw T.zs.lr h.symm
  · exact T.zw.ne h.symm
theorem intA : G.Interior T.region T.a := T.yz.interior T.yR T.zR
theorem intB : G.Interior T.region T.b := T.zx.interior T.zR T.xR
theorem intC : G.Interior T.region T.c := T.xy.interior T.xR T.yR
theorem outP : ¬ G.Interior T.region T.p := fun h => T.uO (h _ T.xu.right)
theorem outQ : ¬ G.Interior T.region T.q := fun h => T.vO (h _ T.yv.right)
theorem outR : ¬ G.Interior T.region T.r := fun h => T.wO (h _ T.zw.right)

theorem tripod : G.Tripod T.region T.x T.p T.q T.r T.u T.v T.w where
  center := T.xR
  live := by
    rintro _ (rfl|rfl|rfl)
    · exact ⟨_,T.xs.l⟩
    · exact ⟨_,T.ys.l⟩
    · exact ⟨_,T.zs.l⟩
  full := by
    rintro _ (rfl|rfl|rfl)
    · exact T.xs.not_leaf
    · exact T.ys.not_leaf
    · exact T.zs.not_leaf
  distinct := ⟨T.xu.disjoint T.yv T.xy.ne (fun h => T.uO (.inr (.inl h))),
    T.xu.disjoint T.zw T.zx.ne.symm (fun h => T.uO (.inr (.inr h))),
    T.yv.disjoint T.zw T.yz.ne (fun h => T.vO (.inr (.inr h)))⟩
  tips := T.separate
  ne := ⟨T.xu.ne.symm,fun h => T.vO (.inl h),fun h => T.wO (.inl h)⟩
  first := T.xu.leg T.xR
  second := T.yv.leg T.yR
  third := T.zw.leg T.zR
  covers := by
    rintro u t _ h i (rfl|rfl|rfl) j
    · rcases T.xs.all t j with rfl | rfl | he
      · exact False.elim (h (T.intB _ i))
      · exact False.elim (h (T.intC _ i))
      · exact .inl he
    · rcases T.ys.all t j with rfl | rfl | he
      · exact False.elim (h (T.intC _ i))
      · exact False.elim (h (T.intA _ i))
      · exact .inr (.inl he)
    · rcases T.zs.all t j with rfl | rfl | he
      · exact False.elim (h (T.intA _ i))
      · exact False.elim (h (T.intB _ i))
      · exact .inr (.inr he)

noncomputable abbrev fan := T.tripod.fan
noncomputable abbrev reduced := T.fan.graph

theorem smaller (N : Catalog V) : T.reduced.order N < G.order N :=
  T.tripod.smaller N T.yR T.xy.ne.symm (fun h => T.uO (h ▸ T.yR))
    T.yv.ne (fun h => T.wO (h ▸ T.yR))

end Triangle
end Network.Net
