import Network.Finite
import Network.Six
import Network.RootSpacing

/-! Maximize the type rank subject to all specified leaf colors.
An interchange at a center preserves the maximum. -/
namespace Network.Net
open Hue
variable {V E C : Type} {G : Net V E} {S T : G.State C} {f : Paint E}
    {x y z w : V} {e d : E} {a b : Hue} {k l : C}

structure Pendant (G : Net V E) (x : V) (e : E) : Prop where
  tip : ∃ z, G.Join x e z ∧ G.Leaf z

theorem Pendant.ordinary (h : G.Pendant x e) (S : G.State C) :
    ∃ b, S.f e = some b := by
  obtain ⟨z,j,leaf⟩ := h.tip
  cases col : S.f e with
  | none => exact False.elim (S.not_leaf col j.right leaf)
  | some b => exact ⟨_,rfl⟩

theorem Pendant.arm (h : G.Pendant x e) {R : G.Ring} (ox : R.On x) :
    ∃ z, G.Join x e z ∧ R.Arm x z ∧ G.Leaf z := by
  obtain ⟨z,j,leaf⟩ := h.tip
  exact ⟨z,j,⟨ox,_,j,fun a => R.on_not_leaf (R.has_on a j.right) leaf⟩,leaf⟩

namespace Family
variable {A : Family S} {B : Family T} {H : Catalog C}

private theorem penalty_one (L : List C) (nd : L.Nodup) (mem : k ∈ L)
    (A : Family S) (B : Family T)
    (same : ∀ i ∈ L, i ≠ k → B.hue i = A.hue i) :
    A.penalty L + (A.hue k).rank = B.penalty L + (B.hue k).rank := by
  induction L with
  | nil => simp at mem
  | cons i t ih =>
    obtain ⟨abs,dis⟩ := List.nodup_cons.mp nd
    rw [penalty,penalty]
    by_cases eq : i = k
    · subst i
      have uniform : ∀ a ∈ t, B.hue a = A.hue a :=
        fun a ha => same a (List.mem_cons_of_mem _ ha) (fun eq => abs (eq ▸ ha))
      have drop : ∀ D : List C, (∀ a ∈ D, B.hue a = A.hue a) → A.penalty D = B.penalty D := by
        intro D
        induction D with
        | nil => simp [penalty]
        | cons j v rec =>
          intro h
          rw [penalty,penalty,h _ (by simp),rec (fun _ ha => h _ (List.mem_cons_of_mem _ ha))]
      rw [drop t uniform]
      have := (A.hue k).bound
      have := (B.hue k).bound
      omega
    have h := ih dis ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      (fun a u => same a (List.mem_cons_of_mem _ u))
    rw [same i (by simp) eq]
    omega

def Leading (A : Family S) (H : Catalog C) :=
  ∀ (T : G.State C) (B : Family T), G.Pinned S.f T.f →
    A.penalty H.all ≤ B.penalty H.all

theorem leading (H : Catalog C) (S : G.State C) :
    ∃ (T : G.State C) (B : Family T), B.Leading H ∧ G.Pinned S.f T.f := by
  obtain ⟨A⟩ := S.family
  let Candidates := {p : (Σ U : G.State C, Family U) // G.Pinned S.f p.1.f}
  let cost : Candidates → Nat := fun p => p.val.2.penalty H.all
  obtain ⟨⟨⟨U,B⟩,pin⟩,opt⟩ := minimize cost ⟨⟨S,A⟩,Pinned.refl G S.f⟩
  exact ⟨U,B,fun T D keep => opt ⟨⟨T,D⟩,pin.trans keep⟩,pin⟩

theorem Leading.high (opt : A.Leading H) : A.High := by
  intro T B pin improve i
  exact (monotone improve H.all).2 (opt T B pin) i (H.mem i)

theorem Leading.exchange (opt : A.Leading H) (pin : G.Pinned S.f T.f)
    (ne : k ≠ l) (a : B.hue k = A.hue l) (b : B.hue l = A.hue k)
    (same : ∀ i, i ≠ k → i ≠ l → B.hue i = A.hue i) : B.Leading H := by
  suffices eq : A.penalty H.all = B.penalty H.all by
    intro U D q
    exact eq ▸ opt U D (pin.trans q)
  have both : ∀ L : List C, L.Nodup → k ∈ L → l ∈ L → A.penalty L = B.penalty L := by
    intro L
    induction L with
    | nil => simp
    | cons i t ih =>
      intro nd km lm
      obtain ⟨abs,dis⟩ := List.nodup_cons.mp nd
      rw [penalty,penalty]
      by_cases ik : i = k
      · subst i
        have h := penalty_one t dis ((List.mem_cons.mp lm).resolve_left ne.symm)
          A B (fun j u jl => same j (fun eq => abs (eq ▸ u)) jl)
        rw [b] at h
        rw [a]
        have := (A.hue k).bound
        have := (A.hue l).bound
        omega
      have tk := (List.mem_cons.mp km).resolve_left (Ne.symm ik)
      by_cases il : i = l
      · subst i
        have h := penalty_one t dis tk A B
          (fun j u jk => same j jk (fun eq => abs (eq ▸ u)))
        rw [a] at h
        rw [b]
        have := (A.hue k).bound
        have := (A.hue l).bound
        omega
      rw [same i ik il,ih dis tk ((List.mem_cons.mp lm).resolve_left (Ne.symm il))]
  exact both _ H.nodup (H.mem k) (H.mem l)

#print axioms Leading.exchange
end Family
end Network.Net
