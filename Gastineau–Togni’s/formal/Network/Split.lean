import Network.Components
import Network.Catalogs

/-!
Split the edges in a specified set, giving each old incidence a fresh
pendant edge. Unsplit edges keep their two old incidences. If at least
one live edge is split, every remaining component contains a leaf.
-/
namespace Network.Net.Split

abbrev Tip (V E : Type) := V × E
abbrev Vertex (V E : Type) := V ⊕ Tip V E
abbrev Edge (V E : Type) := E ⊕ Tip V E

variable {V E : Type} (G : Net V E) (S : E → Prop)

open Classical in
noncomputable def label (x : V) (e : E) : Edge V E :=
  if S e then .inr (x,e) else .inl e

def under : Edge V E → E := Sum.elim id Prod.snd

def inc : Vertex V E → Edge V E → Prop
  | .inl x, .inl e => G.I x e ∧ ¬ S e
  | .inl x, .inr t => x = t.1 ∧ G.I x t.2 ∧ S t.2
  | .inr t, a => a = .inr t ∧ G.I t.1 t.2 ∧ S t.2

variable {G S} {x y z : V} {u v : Vertex V E} {t : Tip V E}
  {e d : E} {a b : Edge V E}

@[simp] theorem under_label (S : E → Prop) (x : V) (e : E) :
    under (label S x e) = e := by
  classical
  by_cases h : S e <;> simp [label,under,h]

theorem inj {S : E → Prop} (h : label S x e = label S x d) : e = d := by
  simpa only [under_label] using congrArg under h

theorem image (S : E → Prop) (i : G.I x e) : inc G S (.inl x) (label S x e) := by
  classical
  by_cases h : S e
  · rw [label,if_pos h]
    exact ⟨rfl,i,h⟩
  · rw [label,if_neg h]
    exact ⟨i,h⟩

theorem source (i : inc G S (.inl x) a) : ∃ e, G.I x e ∧ label S x e = a := by
  classical
  cases a with
  | inl e => exact ⟨e,i.1,if_neg i.2⟩
  | inr t =>
    obtain ⟨w,d⟩ := t
    obtain ⟨rfl,p,q⟩ : x = w ∧ G.I x d ∧ S d := i
    exact ⟨d,p,if_pos q⟩

theorem old (i : inc G S u (.inl e)) : ∃ x, u = .inl x ∧ G.I x e ∧ ¬S e := by
  cases u with
  | inl x => exact ⟨x,rfl,i⟩
  | inr t => exact False.elim (by have := i.1; contradiction)

theorem fresh (i : inc G S u (.inr t)) :
    G.I t.1 t.2 ∧ S t.2 ∧ (u = .inl t.1 ∨ u = .inr t) := by
  cases u with
  | inl x =>
    have eq : x = t.1 := i.1
    exact ⟨eq ▸ i.2.1,i.2.2,.inl (congrArg Sum.inl eq)⟩
  | inr s =>
    have eq : t = s := Sum.inr.inj i.1
    subst s
    exact ⟨i.2.1,i.2.2,.inr rfl⟩

theorem ends (i : inc G S u a) :
    ∃ v, u ≠ v ∧ inc G S v a ∧ ∀ w, inc G S w a → w = u ∨ w = v := by
  cases a with
  | inl e =>
    obtain ⟨x,rfl,ix,k⟩ := old i
    obtain ⟨y,n,j,both⟩ := G.ends ix
    refine ⟨.inl y,fun h => n (Sum.inl.inj h),⟨j,k⟩,?_⟩
    intro w l
    obtain ⟨z,rfl,iz,_⟩ := old l
    exact (both z iz).imp (congrArg Sum.inl) (congrArg Sum.inl)
  | inr t =>
    obtain ⟨ix,k,h|h⟩ := fresh i
    · subst u
      exact ⟨.inr t,by simp,⟨rfl,ix,k⟩,fun _ j => (fresh j).2.2⟩
    · subst u
      exact ⟨.inl t.1,by simp,⟨rfl,ix,k⟩,fun _ j => Or.symm (fresh j).2.2⟩

theorem simple (n : u ≠ v) (i : inc G S u a) (j : inc G S v a)
    (r : inc G S u b) (s : inc G S v b) : a = b := by
  cases u with
  | inr t => exact i.1.trans r.1.symm
  | inl x =>
    cases v with
    | inr t => exact j.1.trans s.1.symm
    | inl y =>
      have ne : x ≠ y := fun h => n (congrArg _ h)
      cases a with
      | inr t => exact False.elim (ne (i.1.trans j.1.symm))
      | inl e =>
        cases b with
        | inr t => exact False.elim (ne (r.1.trans s.1.symm))
        | inl d => exact congrArg Sum.inl (G.simple ne i.1 j.1 r.1 s.1)

def net (G : Net V E) (S : E → Prop) : Net (Vertex V E) (Edge V E) where
  I := inc G S
  ends := ends
  simple := simple
  cubic := by
    intro u a b i j ne
    cases u with
    | inr t => exact False.elim (ne (i.1.trans j.1.symm))
    | inl x =>
      obtain ⟨e,ie,rfl⟩ := source i
      obtain ⟨d,id,rfl⟩ := source j
      have diff : e ≠ d := fun h => ne (congrArg _ h)
      obtain ⟨s,is',es,ds,all⟩ := G.cubic ie id diff
      refine ⟨_,image S is',fun h => es (inj h),fun h => ds (inj h),?_⟩
      intro c k
      obtain ⟨m,im,rfl⟩ := source k
      rcases all m im with rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

theorem tip_leaf (G : Net V E) (S : E → Prop) (t : Tip V E) : (net G S).Leaf (.inr t) :=
  fun _ _ i j => i.1.trans j.1.symm

theorem old_leaf (S : E → Prop) (l : G.Leaf x) : (net G S).Leaf (.inl x) := by
  intro a b i j
  obtain ⟨e,ie,rfl⟩ := source i
  obtain ⟨d,id,rfl⟩ := source j
  exact congrArg _ (l _ _ ie id)

theorem cut (i : G.I x e) (h : S e) : (net G S).Join (.inl x) (.inr (x,e)) (.inr (x,e)) :=
  ⟨⟨rfl,i,h⟩,⟨rfl,i,h⟩,by simp⟩

theorem keep (j : G.Join x e y) (h : ¬S e) :
    (net G S).Join (.inl x) (.inl e) (.inl y) :=
  ⟨⟨j.left,h⟩,⟨j.right,h⟩,fun eq => j.ne (Sum.inl.inj eq)⟩

theorem rooted (conn : G.Connected) (openEdge : ∃ x e, G.I x e ∧ S e) :
    (net G S).Rooted := by
  rintro P part ⟨v,lv,pv⟩
  apply Classical.byContradiction
  intro no
  have ordinary : ∀ x e, P (.inl x) → G.I x e → ¬S e := by
    intro x e px i h
    have j := cut i h
    exact no ⟨_,⟨_,j.right⟩,part ⟨_,j⟩ px,tip_leaf _ _ _⟩
  cases v with
  | inr t => exact no ⟨_,lv,pv,tip_leaf _ _ _⟩
  | inl x =>
    obtain ⟨a,i⟩ := lv
    obtain ⟨e,ix,_⟩ := source i
    have closed : G.Part (fun v => P (.inl v)) := by
      rintro p q ⟨d,j⟩ pp
      exact part ⟨_,keep j (ordinary p d pp j.left)⟩ pp
    obtain ⟨z,d,iz,h⟩ := openEdge
    exact ordinary z d (conn _ ⟨x,⟨e,ix⟩,pv⟩ closed z ⟨d,iz⟩) iz h

def Untouched (G : Net V E) (S : E → Prop) (x : V) := ∀ e, G.I x e → ¬ S e

theorem untouched (h : ¬(net G S).Marked (.inl x)) : Untouched G S x :=
  fun _ i s => h ⟨_,⟨_,cut i s⟩,tip_leaf _ _ _⟩

theorem preserve_close (hx : Untouched G S x) (hy : Untouched G S y) (h : G.Close x y) :
    (net G S).Close (.inl x) (.inl y) := by
  rcases h with rfl|⟨e,j⟩|⟨z,⟨e,j⟩,⟨d,k⟩⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨_,keep j (hx e j.left)⟩)
  · exact .inr (.inr ⟨_,⟨_,keep j (hx e j.left)⟩,⟨_,keep k (hy d k.right)⟩⟩)

#print axioms rooted
end Network.Net.Split
