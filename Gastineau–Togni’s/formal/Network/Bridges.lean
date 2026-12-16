import Network.Fixed

/-!
A bridge can be given an ordinary color at no cost, even when
some other edges are still absent. Iterate this observation and
apply the fixed-edge theorem to all bridges simultaneously.
-/
namespace Network.Subcubic
variable {V E : Type} (G : Subcubic V E)

/-- A cut consisting of just this edge. -/
def Bridge (e : E) := ∃ P : V → Prop,
    (∃ x y, e ∈ G.row x ∧ e ∈ G.row y ∧ P x ∧ ¬P y) ∧
    ∀ ⦃x y d⦄, d ∈ G.row x → d ∈ G.row y → P x → ¬P y → d = e

namespace Bridge
variable {G} {x y : V} {e d : E}

theorem free (f : Paint E) (ix : e ∈ G.row x) :
    ∃ a, ∀ d, d ∈ G.row x → d ≠ e → f d ≠ some a := by
  let h : Paint (Label V E) := Sum.elim f (fun _ => none)
  obtain ⟨a,avail⟩ := Net.missing_at_hole (G := G.pad) (x := .inl x) (e := .inl e)
    (f := Net.put h (.inl e) none) (original.mpr ix)
    (Net.put_at h (.inl e) none)
  refine ⟨a,?_⟩
  intro d i ne hd
  exact avail (.inl d) (original.mpr i)
    ((Net.put_off (E := Label V E) (e := .inl e) (d := .inl d) (fun eq => ne (Sum.inl.inj eq)) h none).trans hd)

def Left (G : Subcubic V E) (P : V → Prop) (e : E) := ∃ x, e ∈ G.row x ∧ P x

open Classical in
noncomputable def join (G : Subcubic V E) (P : V → Prop) (e : E)
    (a b : Hue) (f : Paint E) (d : E) :=
  if d = e then some a else if Left G P d then f d else (f d).map (Hue.swap a b)

/-- Reinsert a single bridge. The coloring on one side undergoes one
color transposition. No fresh blank can appear. -/
theorem insert (bridge : G.Bridge e) (S : E → Prop) (f : Paint E)
    (p : G.ProperAway (fun d => d = e ∨ S d) f) :
    ∃ g, G.ProperAway S g ∧ ∀ d, g d = none → f d = none := by
  classical
  obtain ⟨P,⟨x,y,ix,iy,hx,hy⟩,only⟩ := bridge
  obtain ⟨a,fa⟩ := free f ix
  obtain ⟨b,fb⟩ := free f iy
  let g := join G P e a b f
  have onE : g e = some a := if_pos rfl
  have left : ∀ ⦃z d⦄, d ∈ G.row z → d ≠ e → P z → g d = f d := by
    intro z d i ne pos
    exact (if_neg ne).trans (if_pos (show Left G P d from ⟨z,i,pos⟩))
  have right : ∀ ⦃z d⦄, d ∈ G.row z → d ≠ e → ¬P z →
      g d = (f d).map (Hue.swap a b) := by
    intro z d i ne neg
    have n : ¬Left G P d := fun ⟨v,j,m⟩ => ne (only j i m neg)
    exact (if_neg ne).trans (if_neg n)
  have both : ∀ z, e ∈ G.row z → z = x ∨ z = y := by
    obtain ⟨u,v,_,_,_,all⟩ := G.ends e
    have diff : x ≠ y := fun h => hy (h ▸ hx)
    intro z i
    have hu := all x ix
    have hv := all y iy
    have hz := all z i
    grind
  have avoid : ∀ ⦃z d⦄, e ∈ G.row z → d ∈ G.row z → d ≠ e → g d ≠ some a := by
    intro z d iz j ne
    rcases both z iz with rfl|rfl
    · rw [left j ne hx]
      exact fa _ j ne
    · rw [right j ne hy]
      intro k
      obtain ⟨c,hc,h⟩ := Option.map_eq_some_iff.mp k
      exact fb d j ne (hc.trans (congrArg some ((Hue.swap_inj a b)
        (h.trans (Hue.swap_right a b).symm))))
  refine ⟨g,?_,?_⟩
  · intro z d t c i j nd nt hd ht
    by_cases he : d = e
    · subst d
      by_cases eq : t = e
      · exact eq.symm
      exact False.elim (avoid i j eq (ht.trans (hd.symm.trans onE)))
    by_cases te : t = e
    · subst t
      exact False.elim (avoid j i he (hd.trans (ht.symm.trans onE)))
    have dd := not_or.mpr ⟨he,nd⟩
    have tt := not_or.mpr ⟨te,nt⟩
    by_cases y : P z
    · rw [left i he y] at hd
      rw [left j te y] at ht
      exact p i j dd tt hd ht
    rw [right i he y] at hd
    rw [right j te y] at ht
    obtain ⟨u,hu,cu⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨v,hv,cv⟩ := Option.map_eq_some_iff.mp ht
    have eq := Hue.swap_inj a b (cu.trans cv.symm)
    exact p i j dd tt hu (hv.trans (congrArg some eq.symm))
  · intro d k
    by_cases ne : d = e
    · subst d
      exact False.elim (Option.some_ne_none _ (onE.symm.trans k))
    obtain ⟨z,_,_,i,_⟩ := G.ends d
    by_cases pos : P z
    · exact (left i ne pos).symm.trans k
    rw [right i ne pos] at k
    exact Option.map_eq_none_iff.mp k

theorem restore_list (M : Catalog E) (L : List E) (cut : ∀ d ∈ L, G.Bridge d)
    (f : Paint E) (p : G.ProperAway (fun d => d ∈ L) f) :
    ∃ g, G.Proper g ∧ M.cost g ≤ M.cost f ∧ ∀ d, g d = none → f d = none := by
  induction L generalizing f with
  | nil => exact ⟨f,fun _ _ _ _ i j => p i j (by simp) (by simp),Nat.le_refl _,fun _ => id⟩
  | cons e L ih =>
    simp only [List.mem_cons] at p
    obtain ⟨g,pg,sub⟩ := insert (cut e (by simp)) (fun d => d ∈ L) f p
    have ss : M.blanks g ⊆ M.blanks f := fun _ h => M.blank.mpr (sub _ (M.blank.mp h))
    obtain ⟨h,ph,ch,old⟩ := ih (fun d m => cut _ (List.mem_cons_of_mem _ m)) g pg
    exact ⟨h,ph,Nat.le_trans ch (Lists.size (M.nodup_blanks g) ss).1,fun d m => sub _ (old d m)⟩

/-- Removing any subset of the bridges leaves the optimum unchanged. -/
theorem restore (M : Catalog E) {S : E → Prop} (cut : ∀ d, S d → G.Bridge d)
    (f : Paint E) (p : G.ProperAway S f) : ∃ g, G.Proper g ∧ M.cost g ≤ M.cost f ∧ ∀ d, g d = none → f d = none := by
  classical
  let L := M.all.filter fun d => decide (S d)
  have test : ∀ d, d ∈ L ↔ S d := by simp [L,M.mem]
  exact restore_list M L (fun d h => cut _ ((test d).mp h)) f
    (fun _ _ _ _ i j nd nt => p i j (mt (test _).mpr nd) (mt (test _).mpr nt))

theorem optimal {M : Catalog E} {S : E → Prop} (cut : ∀ d, S d → G.Bridge d)
    {f : Paint E} (opt : G.Optimal M f) : G.OffOptimal S M f := by
  intro g q
  obtain ⟨h,ph,ch,_⟩ := restore M cut g q
  exact Nat.le_trans (opt h ph) ch

end Bridge

#print axioms Bridge.restore
end Network.Subcubic
