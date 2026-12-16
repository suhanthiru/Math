import Network.Path

/-! Kempe interchanges and the matching property of minimum partial
colorings. No matching constraint is assumed on the defect class. -/
namespace Network.Net

open Hue
variable {V E C : Type} (G : Net V E) (f : Paint E) (a b : Hue) (P : V → Prop)

def Closed := ∀ ⦃x y⦄, P x → G.Step f a b x y → P y

noncomputable def interchange : Paint E :=
  fun e => by
    classical
    exact if ∃ x, G.I x e ∧ P x then (f e).map (swap a b) else f e

variable {G f a b P} {x y z : V} {e d s : E} {t : Hue}

theorem interchange_in (j : G.I x e) (h : P x) :
    G.interchange f a b P e = (f e).map (swap a b) := by
  classical
  exact if_pos ⟨_,j,h⟩

theorem interchange_out (cl : G.Closed f a b P) (j : G.I x e) (h : ¬ P x) :
    G.interchange f a b P e = f e := by
  classical
  unfold interchange
  split
  next h' =>
    obtain ⟨y,iy,hy⟩ := h'
    have j' : G.Join y e x := ⟨iy,j,fun he => h (he ▸ hy)⟩
    cases he : f e with
    | none => rfl
    | some c =>
      have ca : c ≠ a := fun eq => h (cl hy ⟨_,j',.inl (he.trans (congrArg some eq))⟩)
      have cb : c ≠ b := fun eq => h (cl hy ⟨_,j',.inr (he.trans (congrArg some eq))⟩)
      simp [swap_fixed ca cb]
  next => rfl

theorem interchange_hole : G.interchange f a b P e = none ↔ f e = none := by
  classical
  unfold interchange
  split <;> simp

theorem interchange_proper (cl : G.Closed f a b P) (pf : G.Proper f) :
    G.Proper (G.interchange f a b P) := by
  intro x e d t he hd ce cd
  by_cases hx : P x
  · rw [interchange_in he hx] at ce
    rw [interchange_in hd hx] at cd
    have ae : f e = some (swap a b t) := by
      simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap a b)) ce
    have ad : f d = some (swap a b t) := by
      simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap a b)) cd
    exact pf he hd ae ad
  · rw [interchange_out cl he hx] at ce
    rw [interchange_out cl hd hx] at cd
    exact pf he hd ce cd

theorem reach_closed (G : Net V E) (f : Paint E) (a b : Hue) (x : V) :
    G.Closed f a b (G.Reach f a b x) := fun _ _ h s => h.more s

namespace State
variable (S : G.State C)

/-- A hole cannot have its two missing colors in different components. -/
theorem connect (h : S.f e = none) (j : G.Join x e y)
    (mx : G.Missing S.f x b) (my : G.Missing S.f y a) : G.Reach S.f a b x y := by
  apply Classical.byContradiction
  intro hy
  let P := G.Reach S.f a b x
  let g := G.interchange S.f a b P
  have cl : G.Closed S.f a b P := reach_closed _ _ _ _ _
  have pf : G.Proper g := interchange_proper cl S.proper
  have mx' : G.Missing g x a := by
    intro u iu hu
    unfold g at hu
    rw [interchange_in iu (Reach.self _ _ _ _ _)] at hu
    apply mx _ iu
    simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap a b)) hu
  have my' : G.Missing g y a := by
    intro u iu hu
    unfold g at hu
    rw [interchange_out cl iu hy] at hu
    exact my _ iu hu
  have fill : G.Proper (put g e (some a)) := by
    apply Proper.put_some pf
    intro v iv d id _ hd
    rcases j.all iv with rfl | rfl
    · exact mx' _ id hd
    · exact my' _ id hd
  have sub : ∀ d, put g e (some a) d = none → S.f d = none := by
    intro d hd
    by_cases he : d = e
    · exact he.symm ▸ h
    · rw [put_off he] at hd
      exact interchange_hole.mp hd
  have bad := S.no_drop fill sub h
  simp at bad

theorem matching (i : G.I x e) (j : G.I x d) (he : S.f e = none)
    (hd : S.f d = none) : e = d := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨y,xy⟩ := G.other i
  obtain ⟨z,xz⟩ := G.other j
  have yz : y ≠ z := by
    intro h
    subst z
    exact ne (xy.same xz)
  obtain ⟨s,st⟩ := G.star i j ne
  obtain ⟨a,hs⟩ : ∃ a, S.f s = some a := by
    cases hp : S.f s with
    | some a => exact ⟨_,rfl⟩
    | none =>
      obtain ⟨b,hb⟩ := missing_at_hole xy.right he
      obtain ⟨u,iu,hu⟩ := S.other_uses he xy.rev hb
      rcases st.all _ iu with rfl | rfl | rfl <;> grind
  let b := if a = X then Y else X
  have ab : a ≠ b := by cases a <;> simp [b]
  let c := third a b
  have tri : Tri a b c := complete ab
  have miss : ∀ u, u ≠ a → G.Missing S.f x u := by
    intro u h
    exact st.missing (by simp [he]) (by simp [hd]) (by simp [hs,h.symm])
  have opposite : ∀ u v, G.Join x v u → S.f v = none → G.Missing S.f u a := by
    intro u v ju hv
    obtain ⟨w,iw,hw⟩ := S.other_uses hv ju (miss b ab.symm)
    obtain ⟨k,ik,hk⟩ := S.other_uses hv ju (miss c tri.2.1.symm)
    obtain ⟨m,star⟩ := G.star ju.right iw (by grind)
    have km : k = m :=
      ((star.all _ ik).resolve_left (by grind)).resolve_left (by have := tri.2.2; grind)
    subst k
    exact star.missing (by simp [hv]) (by simp [hw,ab.symm])
      (by simp [hk,tri.2.1.symm])
  have mx := miss b ab.symm
  have my := opposite y e xy he
  have mz := opposite z d xz hd
  have r1 := S.connect he xy mx my
  have r2 := S.connect hd xz mx mz
  exact (two_tips S.proper r1 r2 (.inr mx) (.inl my) (.inl mz) xy.ne).elim
    xz.ne.symm yz.symm

theorem no_other (i : G.I x e) (j : G.I x d) (he : S.f e = none) (ne : e ≠ d) :
    ∃ a, S.f d = some a := by
  cases hd : S.f d with
  | some a => exact ⟨a,rfl⟩
  | none => exact False.elim (ne (S.matching i j he hd))

#print axioms matching
end State
end Network.Net
