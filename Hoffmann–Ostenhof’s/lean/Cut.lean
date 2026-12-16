import CutBalance

/-! Gluing along a two- or three-edge cut for an arbitrary prescribed
set of zeros. The side predicate retains every incident port. -/
namespace Removable.Cubic
noncomputable section
open Classical

variable {V E : Type}

def mirror (a b x : Label) : Label :=
  if a = kz ∨ b = kz then x else if x = a then b else if x = b then a else x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem mirror_add (a b x y : Label) :
    mirror a b (kadd x y) = kadd (mirror a b x) (mirror a b y) := by
  exact (by decide : ∀ i j k l m n u v : Bool,
    mirror (i,j) (k,l) (kadd (m,n) (u,v)) =
    kadd (mirror (i,j) (k,l) (m,n)) (mirror (i,j) (k,l) (u,v))) a.1 a.2 b.1 b.2 x.1 x.2 y.1 y.2

theorem mirror_zero (a b x : Label) : mirror a b x = kz ↔ x = kz := by
  unfold mirror
  split
  · rfl
  · rename_i h
    have ha : a ≠ kz := fun t => h (Or.inl t)
    have hb : b ≠ kz := fun t => h (Or.inr t)
    by_cases xa : x = a
    · simp [xa,hb,ha]
    by_cases xb : x = b
    · subst x; simp [xa,hb,ha]
    · simp [xa,xb]

theorem mirror_moves (a b : Label) (h : a = kz ↔ b = kz) :
    mirror a b a = b := by
  by_cases ha : a = kz
  · simp [mirror,ha,h.mp ha]
  · have hb := mt h.mpr ha
    simp [mirror,ha,hb]

theorem mirror_out (a b x : Label) (h : a = kz ↔ b = kz) :
    mirror a b x = b ↔ x = a := by
  by_cases ha : a = kz
  · simp [mirror,ha,h.mp ha]
  · have hb := mt h.mpr ha
    by_cases hx : x = a
    · simp [mirror,ha,hb,hx]
    · by_cases xb : x = b
      · subst x
        have ab := Ne.symm hx
        simp [mirror,ha,hb,hx,ab]
      · simp [mirror,ha,hb,hx,xb]

structure Preserves (r : Label → Label) : Prop where
  add : ∀ x y, r (kadd x y) = kadd (r x) (r y)
  nz : ∀ x, r x = kz ↔ x = kz

theorem Preserves.triple {r : Label → Label} (g : Preserves r)
    {a b c : Label} (h : zeroAt a b c) : zeroAt (r a) (r b) (r c) := by
  unfold zeroAt at *
  rw [← g.add,← g.add]
  exact (g.nz _).mpr h

theorem align_two {a b c d : Label}
    (ha : a = kz ↔ c = kz) (hb : b = kz ↔ d = kz) (hab : a = b ↔ c = d) :
    ∃ r, Preserves r ∧ r a = c ∧ r b = d := by
  let B := mirror a c b
  let r := fun x => mirror B d (mirror a c x)
  have hB : B = kz ↔ d = kz := (mirror_zero a c b).trans hb
  have eq : B = c ↔ d = c :=
    (mirror_out a c b ha).trans (eq_comm.trans (hab.trans eq_comm))
  refine ⟨r,⟨?_,?_⟩,?_,mirror_moves B d hB⟩
  · intro x y
    simp only [r,mirror_add]
  · intro x
    exact (mirror_zero _ _ _).trans (mirror_zero _ _ _)
  · dsimp only [r]
    rw [mirror_moves a c ha]
    by_cases u : B = c
    · simp [u,eq.mp u,mirror]
    · have v := mt eq.mpr u
      simp [mirror,Ne.symm u,Ne.symm v]

theorem triple_sum (a b c : Label) : zeroAt a b c ↔ kadd a b = c := by
  exact (by decide : ∀ i j k l m n : Bool,
    kadd (kadd (i,j) (k,l)) (m,n) = kz ↔ kadd (i,j) (k,l) = (m,n)) a.1 a.2 b.1 b.2 c.1 c.2

theorem triple_end {a b c : Label} (t : zeroAt a b c) : a = b ↔ c = kz := by
  rw [← (triple_sum _ _ _).mp t]
  exact (by decide : ∀ i j k l : Bool,
    (i,j) = (k,l) ↔ kadd (i,j) (k,l) = kz) a.1 a.2 b.1 b.2

variable (G : Cubic V E)

def complement (s : V → Bool) : V → Bool := fun v => !s v

@[simp] theorem crossing_other (s : V → Bool) (e : E) :
    G.crossing (complement s) e = G.crossing s e := by
  unfold crossing complement
  exact (by decide : ∀ a b : Bool, ((!a) ^^ (!b)) = (a ^^ b)) _ _

theorem touched_of_cross {s : V → Bool} {e : E} (h : G.crossing s e = true) :
    G.touched s e := by
  unfold crossing at h
  unfold touched
  cases a : s (G.l e) <;> cases b : s (G.r e) <;> simp_all

theorem cross_of_both {s : V → Bool} {e : E}
    (h : G.touched s e) (k : G.touched (complement s) e) :
    G.crossing s e = true := by
  unfold touched at h k
  unfold complement at k
  unfold crossing
  cases a : s (G.l e) <;> cases b : s (G.r e) <;> simp_all

theorem touch_star {s : V → Bool} {v : V} (h : s v = true) {e : E}
    (i : e = G.a v ∨ e = G.b v ∨ e = G.c v) : G.touched s e := by
  rcases (G.inc v e).mp i with rfl|rfl
  · exact Or.inl h
  · exact Or.inr h

def prescribed (D : E → Prop) := ∃ x, G.Flow x ∧ ∀ e, x e = kz ↔ D e

theorem restrict_side {D : E → Prop} (h : G.prescribed D) (s : V → Bool) :
    G.accepts s D := by
  obtain ⟨x,f,z⟩ := h
  exact ⟨x,fun v _ => f v,fun e _ => z e⟩


theorem compose_sides {s : V → Bool} {D : E → Prop} {x y : E → Label}
    (hx : G.onSide s x) (dx : ∀ e, G.touched s e → (x e = kz ↔ D e))
    (hy : G.onSide (complement s) y)
    (dy : ∀ e, G.touched (complement s) e → (y e = kz ↔ D e))
    {r : Label → Label} (hr : Preserves r)
    (agree : ∀ e, G.crossing s e = true → r (y e) = x e) :
    G.prescribed D := by
  let z := fun e => if G.touched s e then x e else r (y e)
  have left (e : E) (he : G.touched s e) : z e = x e := if_pos he
  have right (e : E) (he : G.touched (complement s) e) : z e = r (y e) := by
    by_cases h : G.touched s e
    · exact (left e h).trans (agree e (G.cross_of_both h he)).symm
    · exact if_neg h
  refine ⟨z,?_,?_⟩
  · intro v
    by_cases a : s v = true
    · rw [left _ (G.touch_star a (Or.inl rfl)),
          left _ (G.touch_star a (Or.inr (Or.inl rfl))),
          left _ (G.touch_star a (Or.inr (Or.inr rfl)))]
      exact hx v a
    · have b : complement s v = true := by simp [complement,a]
      rw [right _ (G.touch_star b (Or.inl rfl)),
          right _ (G.touch_star b (Or.inr (Or.inl rfl))),
          right _ (G.touch_star b (Or.inr (Or.inr rfl)))]
      exact hr.triple (hy v b)
  · intro e
    by_cases t : G.touched s e
    · rw [left _ t]; exact dx e t
    · have nc : s (G.l e) ≠ true := fun h => t (Or.inl h)
      have t' : G.touched (complement s) e := Or.inl (by simp [complement,nc])
      rw [right _ t',hr.nz]
      exact dy e t'

theorem ports_same_zero {s : V → Bool} {D : E → Prop} {x y : E → Label}
    (dx : ∀ e, G.touched s e → (x e = kz ↔ D e))
    (dy : ∀ e, G.touched (complement s) e → (y e = kz ↔ D e))
    {e : E} (h : G.crossing s e = true) : y e = kz ↔ x e = kz := by
  have h' : G.crossing (complement s) e = true := (G.crossing_other _ _).trans h
  exact (dy e (G.touched_of_cross h')).trans (dx e (G.touched_of_cross h)).symm

theorem glue_two (vs : Enumeration V) (es : Enumeration E)
    {s : V → Bool} {p q : E} (c : G.CutTwo s p q) (D : E → Prop) :
    G.prescribed D ↔ G.accepts s D ∧ G.accepts (complement s) D := by
  constructor
  · exact fun h => ⟨G.restrict_side h _,G.restrict_side h _⟩
  rintro ⟨⟨x,hx,dx⟩,⟨y,hy,dy⟩⟩
  have d : G.CutTwo (complement s) p q :=
    ⟨c.ne,fun e => (G.crossing_other _ e).trans (c.ports e)⟩
  have u : G.crossing s p = true := by simp [c.ports,mark_off c.ne]
  have ha := G.ports_same_zero dx dy u
  obtain ⟨r,hr,ra,_⟩ := align_two ha ha (iff_of_true rfl rfl)
  refine G.compose_sides hx dx hy dy hr ?_
  intro e he
  by_cases ep : e = p
  · subst e; exact ra
  by_cases eq : e = q
  · subst e
    rw [← G.sum_two vs es c hx,← G.sum_two vs es d hy,ra]
  simp [c.ports,mark_off ep,mark_off eq] at he

theorem glue_three (vs : Enumeration V) (es : Enumeration E)
    {s : V → Bool} {p q t : E} (c : G.CutThree s p q t) (D : E → Prop) :
    G.prescribed D ↔ G.accepts s D ∧ G.accepts (complement s) D := by
  constructor
  · exact fun h => ⟨G.restrict_side h _,G.restrict_side h _⟩
  rintro ⟨⟨x,hx,dx⟩,⟨y,hy,dy⟩⟩
  have d : G.CutThree (complement s) p q t :=
    ⟨c.ne,fun e => (G.crossing_other _ e).trans (c.ports e)⟩
  obtain ⟨pq,qt,pt⟩ := c.ne
  have u : G.crossing s p = true := by simp [c.ports,mark_off pq,mark_off pt]
  have v : G.crossing s q = true := by simp [c.ports,mark_off (Ne.symm pq),mark_off qt]
  have w : G.crossing s t = true := by
    simp [c.ports,mark_off (Ne.symm pt),mark_off (Ne.symm qt)]
  have a := G.sum_three vs es c hx
  have b := G.sum_three vs es d hy
  have same := (triple_end b).trans ((G.ports_same_zero dx dy w).trans (triple_end a).symm)
  obtain ⟨r,hr,ra,rb⟩ := align_two (G.ports_same_zero dx dy u)
    (G.ports_same_zero dx dy v) same
  refine G.compose_sides hx dx hy dy hr ?_
  intro e he
  by_cases ep : e = p
  · subst e; exact ra
  by_cases eq : e = q
  · subst e; exact rb
  by_cases et : e = t
  · subst e
    rw [← (triple_sum _ _ _).mp b,hr.add,ra,rb]
    exact (triple_sum _ _ _).mp a
  simp [c.ports,mark_off ep,mark_off eq,mark_off et] at he

theorem black_two (vs : Enumeration V) (es : Enumeration E)
    {s : V → Bool} {p q : E} (c : G.CutTwo s p q) :
    ¬ G.White p ∧ ¬ G.White q := by
  constructor
  · rintro ⟨x,h,z⟩
    have eq := G.sum_two vs es c (x := x) (fun v _ => h v)
    exact c.ne ((z q).mp (eq.symm.trans ((z p).mpr rfl))).symm
  · rintro ⟨x,h,z⟩
    have eq := G.sum_two vs es c (x := x) (fun v _ => h v)
    exact c.ne ((z p).mp (eq.trans ((z q).mpr rfl)))

theorem white_three (vs : Enumeration V) (es : Enumeration E)
    {s : V → Bool} {p q t : E} (c : G.CutThree s p q t) (e : E) :
    G.White e ↔ G.accepts s (fun j => j = e) ∧
      G.accepts (complement s) (fun j => j = e) :=
  G.glue_three vs es c (fun j => j = e)

theorem white_inside (vs : Enumeration V) (es : Enumeration E)
    {s : V → Bool}
    (c : (∃ p q, G.CutTwo s p q) ∨ (∃ p q r, G.CutThree s p q r))
    {f : E → Hue} (hf : G.Tait f) (e : E)
    (l : s (G.l e) = true) (r : s (G.r e) = true) :
    G.White e ↔ G.accepts s (fun j => j = e) := by
  let D := fun j => j = e
  have other : G.accepts (complement s) D := by
    refine ⟨fun j => (f j).bits,fun v _ => hf.flow v,?_⟩
    intro j hj
    have nz : (f j).bits ≠ kz := by cases f j <;> decide
    have neq : j ≠ e := by
      rintro rfl
      simp [touched,complement,l,r] at hj
    exact iff_of_false nz neq
  have g : G.prescribed D ↔ G.accepts s D ∧ G.accepts (complement s) D := by
    rcases c with ⟨p,q,k⟩|⟨p,q,t,k⟩
    · exact G.glue_two vs es k D
    · exact G.glue_three vs es k D
  exact g.trans (and_iff_left other)

#print axioms glue_two
#print axioms glue_three
#print axioms black_two
#print axioms white_three
#print axioms white_inside
end
end Removable.Cubic
