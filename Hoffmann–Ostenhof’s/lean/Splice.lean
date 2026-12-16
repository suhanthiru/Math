import Network

/-!
The suppression of an edge deletion is represented by quotienting the
edge names by the two local splices. Surviving stars are the vertices
away from the endpoints. A loop produced by a splice repeats a class
in a surviving star and cannot be colored. An unused class (including
the name of the deleted edge itself) has no constraint.
-/

namespace Removable

def decode : Bool × Bool → Hue
  | (true,true) => .blue
  | (false,true) => .green
  | _ => .red

theorem encode_nonzero (x : Bool × Bool) (h : x ≠ kz) : (decode x).bits = x := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

theorem bits_nonzero (x : Hue) : x.bits ≠ kz := by cases x <;> decide

theorem pair_zero (x y : Bool × Bool) :
    (zeroAt kz x y ↔ x = y) ∧ (zeroAt x kz y ↔ x = y) ∧
      (zeroAt x y kz ↔ x = y) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [zeroAt,kz,kadd]

namespace Cubic
variable {V E : Type} (G : Cubic V E)

/-- At a cubic star the nowhere-zero condition is precisely a Tait coloring. -/
theorem klein_iff_tait :
    (∃ f, G.Flow f ∧ ∀ i, f i ≠ kz) ↔ ∃ g, G.Tait g := by
  constructor
  · rintro ⟨f,flow,nz⟩
    refine ⟨fun e => decode (f e),fun v => (tait_xyz _ _ _).mp ?_⟩
    simp only [encode_nonzero _ (nz _)]
    exact flow v
  · rintro ⟨f,t⟩
    exact ⟨fun i => (f i).bits, t.flow, fun i => bits_nonzero _⟩

def Splice (e i j : E) : Prop :=
  i ≠ e ∧ j ≠ e ∧ ∃ v, G.At v e ∧ G.At v i ∧ G.At v j

def Suppressed (e : E) : Prop :=
  ∃ f : Quot (G.Splice e) → Hue, ∀ v, ¬ G.At v e →
    allDiff (f (Quot.mk _ (G.a v))) (f (Quot.mk _ (G.b v))) (f (Quot.mk _ (G.c v)))

theorem splice_same {f : E → Bool × Bool} (hf : G.Flow f) {e : E} (ze : f e = kz)
    {i j : E} (h : G.Splice e i j) : f i = f j := by
  obtain ⟨ni,nj,v,ev,iv,jv⟩ := h
  have he := (G.inc v e).mpr ev
  have hi := (G.inc v i).mpr iv
  have hj := (G.inc v j).mpr jv
  have eq := hf v
  rcases he with rfl|rfl|rfl <;> rw [ze] at eq
  · have h := (pair_zero _ _).1.mp eq
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | contradiction | rfl | exact h | exact h.symm
  · have h := (pair_zero _ _).2.1.mp eq
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | contradiction | rfl | exact h | exact h.symm
  · have h := (pair_zero _ _).2.2.mp eq
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | contradiction | rfl | exact h | exact h.symm

theorem away {e : E} {v : V} (h : ¬G.At v e) :
    G.a v ≠ e ∧ G.b v ≠ e ∧ G.c v ≠ e := by
  have t : ¬(e = G.a v ∨ e = G.b v ∨ e = G.c v) := fun a => h ((G.inc v e).mp a)
  exact ⟨fun a => t (.inl a.symm), fun b => t (.inr (.inl b.symm)),
    fun c => t (.inr (.inr c.symm))⟩

/-- A unique-zero Klein flow exists exactly when the spliced stars have
a proper coloring, allowing parallel edges and discarded circuits. -/
theorem white_iff_suppressed (e : E) : G.White e ↔ G.Suppressed e := by
  classical
  constructor
  · rintro ⟨x,flow,zero⟩
    have nz (j : E) (h : j ≠ e) : x j ≠ kz := fun z => h ((zero j).mp z)
    have compat : ∀ i j, G.Splice e i j → decode (x i) = decode (x j) :=
      fun _ _ h => congrArg decode (G.splice_same flow ((zero e).mpr rfl) h)
    refine ⟨Quot.lift (fun i => decode (x i)) compat, ?_⟩
    intro v h
    obtain ⟨ha,hb,hc⟩ := G.away h
    change allDiff (decode (x (G.a v))) (decode (x (G.b v))) (decode (x (G.c v)))
    apply (tait_xyz _ _ _).mp
    rw [encode_nonzero _ (nz _ ha),encode_nonzero _ (nz _ hb),encode_nonzero _ (nz _ hc)]
    exact flow v
  · rintro ⟨f,t⟩
    let y := fun j => (f (Quot.mk _ j)).bits
    let x := fun j => if j = e then kz else y j
    have compat {i j : E} (h : G.Splice e i j) : y i = y j :=
      congrArg (fun z => (f z).bits) (Quot.sound h)
    refine ⟨x,?_,?_⟩
    · intro v
      by_cases h : G.At v e
      · have a : G.At v (G.a v) := (G.inc v _).mp (.inl rfl)
        have b : G.At v (G.b v) := (G.inc v _).mp (.inr (.inl rfl))
        have c : G.At v (G.c v) := (G.inc v _).mp (.inr (.inr rfl))
        obtain ⟨ab,bc,ac⟩ := G.distinct v
        have ne {i j : E} (ij : i ≠ j) (h' : e = j) : i ≠ e :=
          fun ie => ij (ie.trans h')
        rcases (G.inc v e).mpr h with he|he|he
        · have be := ne ab.symm he
          have ce := ne ac.symm he
          simp only [x,if_neg be,if_neg ce,if_pos he.symm]
          exact (pair_zero _ _).1.mpr (compat ⟨be,ce,v,h,b,c⟩)
        · have ae := ne ab he
          have ce := ne bc.symm he
          simp only [x,if_neg ae,if_neg ce,if_pos he.symm]
          exact (pair_zero _ _).2.1.mpr (compat ⟨ae,ce,v,h,a,c⟩)
        · have ae := ne ac he
          have be := ne bc he
          simp only [x,if_neg ae,if_neg be,if_pos he.symm]
          exact (pair_zero _ _).2.2.mpr (compat ⟨ae,be,v,h,a,b⟩)
      · obtain ⟨ha,hb,hc⟩ := G.away h
        simp only [x,if_neg ha,if_neg hb,if_neg hc]
        exact (tait_xyz _ _ _).mpr (t v h)
    · intro j
      by_cases he : j = e
      · simp [x,he]
      · simp [x,he,y,bits_nonzero]

#print axioms klein_iff_tait
#print axioms white_iff_suppressed
end Cubic
end Removable
