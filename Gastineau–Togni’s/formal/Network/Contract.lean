import Network.Finite

/-!
Contraction of a region to a vertex with three arms. A triangle keeps
three original boundary edges. A two-terminal region instead keeps two
boundary edges and one internal label for a new pendant edge. In both
cases every surviving outside incidence is unchanged.
-/
namespace Network.Net
variable {V E : Type} (G : Net V E)

def Live (x : V) := ∃ e, G.I x e
def Connected := ∀ P : V → Prop, (∃ x, G.Live x ∧ P x) →
  (∀ ⦃x y⦄, G.Adj x y → P x → P y) → ∀ x, G.Live x → P x

noncomputable def vertices (N : Catalog V) : List V := by
  classical
  exact N.all.filter fun x => decide (G.Live x)
noncomputable def order (N : Catalog V) := (G.vertices N).length

@[simp] theorem vertices_mem {x : V} {N : Catalog V} :
    x ∈ G.vertices N ↔ G.Live x := by classical simp [vertices,N.mem]

def Interior (R : V → Prop) (e : E) := ∀ x, G.I x e → R x

/-- A three-valent replacement for a region R. An arm whose tip
lies inside R will be a new pendant edge. -/
structure Fan (R : V → Prop) where
  b : V
  center : R b
  live : ∀ x, R x → G.Live x
  full : ∀ x, R x → ¬G.Leaf x
  arm : E → Prop
  three : ∃ e d s, e ≠ d ∧ e ≠ s ∧ d ≠ s ∧
    ∀ t, arm t ↔ t = e ∨ t = d ∨ t = s
  tip : E → V
  other : ∀ ⦃e⦄, arm e → tip e ≠ b
  inj : ∀ ⦃e d⦄, arm e → arm d → tip e = tip d → e = d
  origin : ∀ ⦃e⦄, arm e → ∃ y, R y ∧ G.I y e
  exit : ∀ ⦃x e y⦄, ¬R x → G.I x e → R y → G.I y e → arm e ∧ x = tip e
  enters : ∀ ⦃e⦄, arm e → ¬R (tip e) → G.I (tip e) e

variable {G} {R : V → Prop} {x y z : V} {e d s : E}
namespace Fan
variable (F : G.Fan R)

def inc (x : V) (e : E) :=
  (¬R x ∧ G.I x e) ∨ (F.arm e ∧ (x = F.b ∨ x = F.tip e))

theorem outside (h : ¬R x) : F.inc x e ↔ G.I x e := by
  refine ⟨?_,fun i => .inl ⟨h,i⟩⟩
  rintro (⟨_,i⟩|⟨a,eq|eq⟩)
  · exact i
  · exact False.elim (h (eq.symm ▸ F.center))
  · subst x; exact F.enters a h

theorem at_b : F.inc F.b e ↔ F.arm e := by
  refine ⟨?_,fun a => .inr ⟨a,.inl rfl⟩⟩
  rintro (⟨h,_⟩|⟨a,_⟩)
  · exact False.elim (h F.center)
  · exact a

theorem arm_ends (a : F.arm e) : F.inc x e ↔ x = F.b ∨ x = F.tip e := by
  refine ⟨?_,fun h => .inr ⟨a,h⟩⟩
  rintro (⟨h,i⟩|⟨_,h⟩)
  · obtain ⟨y,r,j⟩ := F.origin a
    exact .inr (F.exit h i r j).2
  · exact h

theorem no_arm (a : ¬F.arm e) (i : F.inc x e) : ¬R x ∧ G.I x e :=
  i.resolve_right (fun h => a h.1)

theorem old_ends (a : ¬F.arm e) (i : F.inc x e) (j : G.I y e) : ¬R y :=
  fun r => a (F.exit (F.no_arm a i).1 (F.no_arm a i).2 r j).1

theorem ends (i : F.inc x e) :
    ∃ y, x ≠ y ∧ F.inc y e ∧ ∀ z, F.inc z e → z = x ∨ z = y := by
  by_cases a : F.arm e
  · rcases (F.arm_ends a).mp i with rfl | rfl
    · exact ⟨_,(F.other a).symm,(F.arm_ends a).mpr (.inr rfl),fun _ => (F.arm_ends a).mp⟩
    · exact ⟨_,F.other a,F.at_b.mpr a,fun _ h => ((F.arm_ends a).mp h).symm⟩
  obtain ⟨y,j⟩ := G.other (F.no_arm a i).2
  exact ⟨y,j.ne,(F.outside (F.old_ends a i j.right)).mpr j.right,
    fun _ k => j.all (F.no_arm a k).2⟩

theorem at_tip (r : R x) (ne : x ≠ F.b) (i : F.inc x e) : F.arm e ∧ x = F.tip e := by
  obtain ⟨a,h⟩ := i.resolve_left (fun t => t.1 r)
  exact ⟨a,h.resolve_left ne⟩

theorem tip_only (r : R x) (ne : x ≠ F.b) (i : F.inc x e) (j : F.inc x d) : e = d := by
  obtain ⟨a,he⟩ := F.at_tip r ne i
  obtain ⟨b,hd⟩ := F.at_tip r ne j
  exact F.inj a b (he.symm.trans hd)

theorem simple (ne : x ≠ y) (i : F.inc x e) (j : F.inc y e)
    (k : F.inc x d) (l : F.inc y d) : e = d := by
  by_cases hb : x = F.b
  · subst x
    have a := F.at_b.mp i
    have b := F.at_b.mp k
    exact F.inj a b ((((F.arm_ends a).mp j).resolve_left ne.symm).symm.trans
      (((F.arm_ends b).mp l).resolve_left ne.symm))
  by_cases hc : y = F.b
  · subst y
    have a := F.at_b.mp j
    have b := F.at_b.mp l
    exact F.inj a b ((((F.arm_ends a).mp i).resolve_left ne).symm.trans
      (((F.arm_ends b).mp k).resolve_left ne))
  by_cases r : R x
  · exact F.tip_only r hb i k
  by_cases t : R y
  · exact F.tip_only t hc j l
  exact G.simple ne ((F.outside r).mp i) ((F.outside t).mp j)
    ((F.outside r).mp k) ((F.outside t).mp l)

theorem cubic (i : F.inc x e) (j : F.inc x d) (ne : e ≠ d) :
    ∃ s, F.inc x s ∧ e ≠ s ∧ d ≠ s ∧ ∀ t, F.inc x t → t = e ∨ t = d ∨ t = s := by
  by_cases r : R x
  · have eq : x = F.b := Classical.byContradiction fun h => ne (F.tip_only r h i j)
    subst x
    obtain ⟨u,v,w,uv,uw,vw,all⟩ := F.three
    simp only [F.at_b,all] at i j ⊢
    rcases i with rfl | rfl | rfl <;> rcases j with rfl | rfl | rfl <;>
      first | contradiction | (refine ⟨u,?_⟩; grind) | (refine ⟨v,?_⟩; grind) |
        (refine ⟨w,?_⟩; grind)
  simp only [F.outside r] at i j ⊢
  exact G.cubic i j ne

def graph : Net V E where
  I := F.inc
  ends := F.ends
  simple := F.simple
  cubic := F.cubic

theorem hub (a : F.arm e) : F.graph.Join F.b e (F.tip e) :=
  ⟨F.at_b.mpr a,(F.arm_ends a).mpr (.inr rfl),(F.other a).symm⟩

theorem pendant (r : R x) (ne : x ≠ F.b) : F.graph.Leaf x :=
  fun _ _ => F.tip_only r ne

theorem leaf (r : ¬R x) (h : G.Leaf x) : F.graph.Leaf x :=
  fun _ _ i j => h _ _ ((F.outside r).mp i) ((F.outside r).mp j)

theorem smaller (N : Catalog V) (r : R x) (ne : x ≠ F.b)
    (no : ∀ e, F.arm e → x ≠ F.tip e) : F.graph.order N < G.order N := by
  have nd : (F.graph.vertices N).Nodup := by
    classical exact N.nodup.sublist List.filter_sublist
  apply Lists.strict nd _ (G.vertices_mem.mpr (F.live _ r))
  · rw [vertices_mem]
    rintro ⟨e,i⟩
    obtain ⟨a,h⟩ := F.at_tip r ne i
    exact no e a h
  · intro v h
    obtain ⟨e,i⟩ := F.graph.vertices_mem.mp h
    apply G.vertices_mem.mpr
    by_cases t : R v
    · exact F.live _ t
    · exact ⟨e,(F.outside t).mp i⟩

end Fan
end Network.Net
