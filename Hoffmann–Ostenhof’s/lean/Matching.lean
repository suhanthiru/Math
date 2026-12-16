import Splice

/-!
A deletion with a common repeated hue at both endpoints corresponds
to two perfect matchings with a single common edge. We also prove
that these pairs and chords together detect every successful deletion.
-/
namespace Removable
namespace Cubic
variable {V E : Type} (G : Cubic V E)

def one (a b c : Bool) :=
  (a = true ∧ b = false ∧ c = false) ∨
  (a = false ∧ b = true ∧ c = false) ∨
  (a = false ∧ b = false ∧ c = true)

def Perfect (m : E → Bool) := ∀ v, one (m (G.a v)) (m (G.b v)) (m (G.c v))

def Single (e : E) :=
  ∃ m n, G.Perfect m ∧ G.Perfect n ∧ ∀ j, (m j = true ∧ n j = true) ↔ j = e

def Off (e : E) (f : E → Hue) :=
  ∀ v, ¬ G.At v e → allDiff (f (G.a v)) (f (G.b v)) (f (G.c v))

def ConstantAt (e : E) (f : E → Hue) (v : V) (d : Hue) :=
  ∀ j, G.At v j → j ≠ e → f j = d

def EqualState (e : E) :=
  ∃ f d, G.Off e f ∧ ∀ v, G.At v e → G.ConstantAt e f v d

theorem perfect_off {m : E → Bool} (h : G.Perfect m) {v : V} {e j : E}
    (he : G.At v e) (hj : G.At v j) (ne : j ≠ e) (t : m e = true) :
    m j = false := by
  have a := h v
  rcases (G.inc v e).mpr he with rfl|rfl|rfl <;>
    rcases (G.inc v j).mpr hj with rfl|rfl|rfl <;>
    simp_all [one]

def paint (a b : Bool) : Hue := if a then .red else if b then .green else .blue

theorem paint_rule :
    ∀ a b c i j k : Bool, one a b c → one i j k →
      ¬ (a = true ∧ i = true) → ¬ (b = true ∧ j = true) →
      ¬ (c = true ∧ k = true) → allDiff (paint a i) (paint b j) (paint c k) := by
  rintro a b c i j k (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> simp [paint,allDiff]

theorem equal_of_single {e : E} (h : G.Single e) : G.EqualState e := by
  obtain ⟨m,n,ma,nb,cap⟩ := h
  refine ⟨fun j => paint (m j) (n j), .blue, ?_, ?_⟩
  · intro v hv
    obtain ⟨a,b,c⟩ := G.away hv
    exact paint_rule _ _ _ _ _ _ (ma v) (nb v)
      (fun t => a ((cap _).mp t)) (fun t => b ((cap _).mp t)) (fun t => c ((cap _).mp t))
  · intro v ev j jv ne
    obtain ⟨p,q⟩ := (cap e).mpr rfl
    dsimp
    rw [G.perfect_off ma ev jv ne p,G.perfect_off nb ev jv ne q]
    rfl

theorem hue_pair (d : Hue) : ∃ a b : Hue, allDiff a b d := by
  cases d
  · exact ⟨.green,.blue, by unfold allDiff; decide⟩
  · exact ⟨.red,.blue, by unfold allDiff; decide⟩
  · exact ⟨.red,.green, by unfold allDiff; decide⟩

theorem pick_rule (x y z d : Hue) (h : allDiff x y z) :
    one (decide (x = d)) (decide (y = d)) (decide (z = d)) := by
  revert h
  cases x <;> cases y <;> cases z <;> cases d <;> unfold one allDiff <;> decide

theorem single_of_equal {e : E} (h : G.EqualState e) : G.Single e := by
  classical
  obtain ⟨f,d,good,same⟩ := h
  obtain ⟨x,y,xy,yd,xd⟩ := hue_pair d
  let pick := fun (k : Hue) (j : E) => if j = e then true else decide (f j = k)
  have pm (k : Hue) (ne : k ≠ d) : G.Perfect (pick k) := by
    intro v
    by_cases atv : G.At v e
    · have corner (j : E) (jv : G.At v j) : pick k j = decide (j = e) := by
        by_cases hi : j = e
        · simp [pick,hi]
        · simp [pick,hi,same v atv j jv hi,Ne.symm ne]
      rw [corner _ ((G.inc v _).mp (.inl rfl)),
          corner _ ((G.inc v _).mp (.inr (.inl rfl))),
          corner _ ((G.inc v _).mp (.inr (.inr rfl)))]
      obtain ⟨p,q,r⟩ := G.distinct v
      rcases (G.inc v e).mpr atv with he|he|he <;>
        simp [one,he,p,q,r,Ne.symm p,Ne.symm q,Ne.symm r]
    · obtain ⟨p,q,r⟩ := G.away atv
      simp only [pick,if_neg p,if_neg q,if_neg r]
      exact pick_rule _ _ _ k (good v atv)
  refine ⟨pick x,pick y,pm x xd,pm y yd,fun j => ?_⟩
  by_cases hj : j = e
  · simp [pick,hj]
  · simp only [pick,if_neg hj,decide_eq_true_eq]
    exact ⟨fun t => False.elim (xy (t.1.symm.trans t.2)),fun e => False.elim (hj e)⟩

theorem single_iff_equal (e : E) : G.Single e ↔ G.EqualState e :=
  ⟨G.equal_of_single,G.single_of_equal⟩

theorem white_of_equal {e : E} (h : G.EqualState e) : G.White e := by
  obtain ⟨f,d,good,same⟩ := h
  apply (G.white_iff_suppressed e).mpr
  have compat : ∀ i j, G.Splice e i j → f i = f j := by
    rintro i j ⟨ni,nj,v,ev,iv,jv⟩
    exact (same v ev i iv ni).trans (same v ev j jv nj).symm
  exact ⟨Quot.lift f compat,good⟩

theorem white_of_single {e : E} (h : G.Single e) : G.White e :=
  G.white_of_equal (G.equal_of_single h)

#print axioms single_iff_equal
#print axioms white_of_single

theorem good_of_flow {x : E → Bool × Bool} (h : G.Flow x) {e : E}
    (nz : ∀ j, x j = kz ↔ j = e) {f : E → Hue}
    (fdef : ∀ j, j ≠ e → f j = decode (x j)) : G.Off e f := by
  have ok (j : E) (hj : j ≠ e) : (f j).bits = x j := by
    rw [fdef j hj]
    exact encode_nonzero _ (fun z => hj ((nz j).mp z))
  intro v hv
  obtain ⟨ha,hb,hc⟩ := G.away hv
  apply (tait_xyz _ _ _).mp
  rw [ok _ ha,ok _ hb,ok _ hc]
  exact h v

theorem same_of_flow {x : E → Bool × Bool} (h : G.Flow x) {e : E}
    (he : x e = kz) {v : V} (ev : G.At v e) :
    ∃ d, ∀ j, G.At v j → j ≠ e → decode (x j) = d := by
  have other : ∃ i, G.At v i ∧ i ≠ e := by
    by_cases z : G.a v = e
    · exact ⟨G.b v,(G.inc v _).mp (.inr (.inl rfl)),z ▸ (G.distinct v).1.symm⟩
    · exact ⟨G.a v,(G.inc v _).mp (.inl rfl),z⟩
  obtain ⟨i,iv,ni⟩ := other
  exact ⟨decode (x i), fun j jv nj =>
    congrArg decode (G.splice_same h he ⟨nj,ni,v,ev,jv,iv⟩)⟩

theorem off_swap {e : E} {f : E → Hue} (h : G.Off e f) : G.Off e (G.swap e f) := by
  intro v hv
  have ha : G.At v (G.a v) := (G.inc v _).mp (.inl rfl)
  have hb : G.At v (G.b v) := (G.inc v _).mp (.inr (.inl rfl))
  have hc : G.At v (G.c v) := (G.inc v _).mp (.inr (.inr rfl))
  rw [G.swap_at e f ha,G.swap_at e f hb,G.swap_at e f hc]
  split
  · have inj (x y : Hue) (he : (f e).flip x = (f e).flip y) : x = y := by
      simpa using congrArg (f e).flip he
    obtain ⟨ab,bc,ac⟩ := h v hv
    exact ⟨fun z => ab (inj _ _ z),fun z => bc (inj _ _ z),fun z => ac (inj _ _ z)⟩
  · exact h v hv

def ExposedEdge (e : E) :=
  ∃ f, G.Tait f ∧ G.Access f (f e) (G.l e) (G.r e)

theorem expose_from_partial {x : E → Bool × Bool} (h : G.Flow x) {e : E}
    (nz : ∀ j, x j = kz ↔ j = e) {d : Hue} {f : E → Hue}
    (fe : f e = d) (fdef : ∀ j, j ≠ e → f j = decode (x j))
    (p : G.Access f d (G.l e) (G.r e)) : G.ExposedEdge e := by
  classical
  obtain ⟨s,hs,bs⟩ := p
  let t := fun j => s j ^^ mark e j
  have even (v : V) : G.bd t v = false := by
    dsimp [t]
    rw [G.bd_xor s (fun i => mark e i),bs,G.bd_single,Bool.xor_self]
  let y := fun j => toggle (x j) d.bits (t j)
  have flow : G.Flow y :=
    fun v => toggle_zero _ _ _ _ _ _ _ (h v) (even v)
  have ye : y e = d.bits := by
    simp [y,t,(nz e).mpr rfl,hs e fe,toggle,kadd,kz]
  have nz' (j : E) : y j ≠ kz := by
    by_cases hj : j = e
    · rw [hj,ye]
      exact bits_nonzero d
    · have ne : x j ≠ kz := fun z => hj ((nz j).mp z)
      have enc : x j = (f j).bits := by rw [fdef j hj,encode_nonzero _ ne]
      dsimp only [y]
      unfold Ne
      rw [enc,toggle_hue]
      rintro ⟨eq,tt⟩
      simp [t,mark_off (Ne.symm hj),hs j eq] at tt
  have de : decode (y e) = d := by
    rw [ye]
    cases d <;> rfl
  refine ⟨fun j => decode (y j), ?_, ?_⟩
  · intro v
    apply (tait_xyz _ _ _).mp
    simp only [encode_nonzero _ (nz' _)]
    exact flow v
  · change G.Access (fun j => decode (y j)) (decode (y e)) (G.l e) (G.r e)
    rw [de]
    refine ⟨s,?_,bs⟩
    intro j hj
    by_cases z : j = e
    · exact z.symm ▸ hs e fe
    · by_cases u : s j = true
      · have eq : y j = d.bits := by rw [← hj,encode_nonzero _ (nz' _)]
        have bad : x j = kz := by
          have xor : ∀ a b : Bool, (a ^^ b) = b → a = false := by decide
          change toggle (x j) d.bits (t j) = d.bits at eq
          simp only [t,u,mark_off (Ne.symm z),Bool.xor_false,toggle,if_pos rfl] at eq
          exact Prod.ext (xor _ _ (congrArg Prod.fst eq)) (xor _ _ (congrArg Prod.snd eq))
        exact False.elim (z ((nz j).mp bad))
      · exact Bool.eq_false_iff.mpr u

theorem third_hue (x y : Hue) (h : x ≠ y) :
    ∃ d : Hue, x ≠ d ∧ y ≠ d := by
  cases x <;> cases y
  · contradiction
  · exact ⟨.blue,by decide⟩
  · exact ⟨.green,by decide⟩
  · exact ⟨.blue,by decide⟩
  · contradiction
  · exact ⟨.red,by decide⟩
  · exact ⟨.green,by decide⟩
  · exact ⟨.red,by decide⟩
  · contradiction

/-- Exhaustive alternatives. This is a graph statement about deletion
and two witnesses, and uses no native evaluation or finiteness hypotheses. -/
theorem white_iff_single_or_exposed (e : E) :
    G.White e ↔ G.Single e ∨ G.ExposedEdge e := by
  classical
  constructor
  · rintro ⟨x,flow,nz⟩
    have ze := (nz e).mpr rfl
    obtain ⟨a,la⟩ := G.same_of_flow flow ze (v:=G.l e) (.inl rfl)
    obtain ⟨b,rb⟩ := G.same_of_flow flow ze (v:=G.r e) (.inr rfl)
    by_cases eq : a = b
    · subst b
      left
      apply G.single_of_equal
      refine ⟨fun j => decode (x j),a,G.good_of_flow flow nz (fun _ _ => rfl),?_⟩
      intro v hv
      rcases hv with rfl|rfl
      · exact la
      · exact rb
    obtain ⟨d,ad,bd⟩ := third_hue a b eq
    let f := fun j => if j = e then d else decode (x j)
    have fe : f e = d := if_pos rfl
    have off (j : E) (hj : j ≠ e) : f j = decode (x j) := if_neg hj
    by_cases p : G.Access f d (G.l e) (G.r e)
    · exact .inr (G.expose_from_partial flow nz fe off p)
    left
    apply G.single_of_equal
    refine ⟨G.swap e f,b,G.off_swap (G.good_of_flow flow nz off),?_⟩
    rintro v (hv|hv) j jv ne <;> subst v
    · rw [G.swap_at e f jv,fe,if_pos (G.access_self f d (G.l e)),off j ne,la j jv ne]
      exact (Hue.flip_comp d a b ad bd).mpr eq
    · rw [G.swap_at e f jv,fe,if_neg p,off j ne,rb j jv ne]
  · rintro (h|⟨f,t,p⟩)
    · exact G.white_of_single h
    · exact G.white_of_access t e p

#print axioms white_iff_single_or_exposed

end Cubic
end Removable
