import Network.Split

/-!
If deleting a set of edges leaves the resistance unchanged, preserve
their ordinary colors and protect their endpoints. This is first proved
in the cubic network with leaves. Optimality off the set is expressed
by omitting incidences in the properness test, keeping the cost function.
-/
namespace Network.Net
variable {V E : Type} (G : Net V E) (S : E → Prop) (M : Catalog E)

def ProperAway (f : Paint E) := ∀ ⦃x e d a⦄, G.I x e → G.I x d → ¬S e → ¬S d →
    f e = some a → f d = some a → e = d

def OffOptimal (f : Paint E) := ∀ g, G.ProperAway S g → M.cost f ≤ M.cost g

variable {G S M} {f : Paint E}

theorem OffOptimal.ordinary (opt : G.OffOptimal S M f) (p : G.Proper f) :
    ∀ e, S e → f e ≠ none := by
  intro e h b
  let g := put f e (some .X)
  have onE : g e = some .X := put_at _ _ _
  have off : ∀ d, ¬S d → g d = f d :=
    fun d n => put_off (fun eq : d = e => n (eq.symm ▸ h)) f _
  have pg : G.ProperAway S g := by
    intro x a d c ia id na nd ha hd
    exact p ia id ((off a na).symm.trans ha) ((off d nd).symm.trans hd)
  have sub : M.blanks g ⊆ M.blanks f := by
    intro d m
    have k := M.blank.mp m
    by_cases he : d = e
    · exact M.blank.mpr (he.symm ▸ b)
    · exact M.blank.mpr ((put_off he f (some .X)).symm.trans k)
  exact Nat.not_le_of_lt (Lists.strict (M.nodup_blanks g) sub (M.blank.mpr b)
    (fun m => Option.some_ne_none _ (onE.symm.trans (M.blank.mp m)))) (opt g pg)

namespace Split

def supply (f : Paint E) : Paint (Edge V E) :=
  Sum.elim f (fun t => some ((f t.2).getD .X))

open Classical in
noncomputable def restore (S : E → Prop) (f : Paint E) (g : Paint (Edge V E)) : Paint E :=
  fun e => if S e then f e else g (.inl e)

variable {x y : V} {e d : E} {g : Paint (Edge V E)}

theorem supplied (ord : ∀ a, S a → f a ≠ none) (x : V) (e : E) :
    supply f (label S x e) = f e := by
  classical
  by_cases h : S e
  · rw [label,if_pos h]
    change some ((f e).getD .X) = f e
    cases he : f e with
    | none => exact False.elim (ord e h he)
    | some => rfl
  · rw [label,if_neg h]
    rfl

theorem proper (p : G.Proper f) (ord : ∀ a, S a → f a ≠ none) :
    (net G S).Proper (supply f) := by
  intro u a b c i j ha hb
  cases u with
  | inr t => exact tip_leaf G S t _ _ i j
  | inl v =>
    obtain ⟨e,ie,rfl⟩ := source i
    obtain ⟨d,id,rfl⟩ := source j
    rw [supplied ord] at ha hb
    exact congrArg _ (p ie id ha hb)

theorem minimum (N : Catalog V) (p : G.Proper f) (opt : G.OffOptimal S M f) :
    (net G S).Minimum (M.sum (N.product M)) (supply f) ∧
    (M.sum (N.product M)).cost (supply f) = M.cost f := by
  have same : (M.sum (N.product M)).cost (supply f) = M.cost f := by
    have all : ∀ t : Tip V E, supply f (.inr t) ≠ none :=
      fun t => Option.some_ne_none ((f t.2).getD .X)
    rw [Catalog.cost_sum,(N.product M).no_blanks _ all,Nat.add_zero]
    rfl
  refine ⟨⟨proper p (opt.ordinary p),?_⟩,same⟩
  intro g pg
  have off : G.ProperAway S (fun e => g (.inl e)) := by
    intro x a d c ia id na nd ha hd
    exact Sum.inl.inj (@pg (.inl x) (.inl a) (.inl d) c ⟨ia,na⟩ ⟨id,nd⟩ ha hd)
  rw [same,Catalog.cost_sum]
  exact Nat.le_trans (opt _ off) (Nat.le_add_right _ _)

theorem saved (h : S e) : restore S f g e = f e := by
  classical
  exact if_pos h

theorem at_vertex (ord : ∀ a, S a → f a ≠ none)
    (pin : (net G S).Pinned (supply f) g) (i : G.I x e) :
    restore S f g e = g (label S x e) := by
  classical
  by_cases h : S e
  · have k := supplied ord x e
    rw [label,if_pos h] at k
    rw [saved h,label,if_pos h]
    exact k.symm.trans (pin (cut i h).right (tip_leaf _ _ _)).symm
  · rw [restore,if_neg h,label,if_neg h]

theorem blank (ord : ∀ a, S a → f a ≠ none) (b : restore S f g e = none) :
    ¬S e ∧ g (.inl e) = none := by
  classical
  have n : ¬S e := fun h => ord e h ((saved h).symm.trans b)
  exact ⟨n, (if_neg n : restore S f g e = _).symm.trans b⟩

theorem on_border (ord : ∀ a, S a → f a ≠ none) (pg : (net G S).Packing g)
    (b : restore S f g e = none) (i : G.I x e) : Untouched G S x := by
  obtain ⟨n,a⟩ := blank ord b
  exact untouched (pg.2 (.inl e) a (.inl x) ⟨i,n⟩).2.1

theorem restored (ord : ∀ a, S a → f a ≠ none) (pg : (net G S).Packing g)
    (pin : (net G S).Pinned (supply f) g) : G.Packing (restore S f g) := by
  refine ⟨?_,?_⟩
  · intro x e d c i j he hd
    rw [at_vertex ord pin i] at he
    rw [at_vertex ord pin j] at hd
    exact inj (@pg.1 (.inl x) _ _ c (image S i) (image S j) he hd)
  intro e b x i
  obtain ⟨n,a⟩ := blank ord b
  obtain ⟨leaf,mark,sep⟩ := pg.2 (.inl e) a (.inl x) ⟨i,n⟩
  have free := untouched mark
  refine ⟨fun l => leaf (old_leaf S l),?_,?_⟩
  · rintro ⟨y,⟨d,j⟩,l⟩
    exact mark ⟨_,⟨_,keep j (free d j.left)⟩,old_leaf S l⟩
  intro d b' ne y j h
  obtain ⟨n',a'⟩ := blank ord b'
  exact sep (.inl d) a' (fun eq => ne (Sum.inl.inj eq)) (.inl y) ⟨j,n'⟩
    (preserve_close free (on_border ord pg b' j) h)

theorem cost (ord : ∀ a, S a → f a ≠ none) (N : Catalog V) (M : Catalog E)
    (g : Paint (Edge V E)) : M.cost (restore S f g) ≤ (M.sum (N.product M)).cost g := by
  have sub : M.blanks (restore S f g) ⊆ M.blanks (fun e => g (.inl e)) :=
    fun _ h => M.blank.mpr (blank ord (M.blank.mp h)).2
  rw [Catalog.cost_sum]
  exact Nat.le_trans (Lists.size (M.nodup_blanks _) sub).1 (Nat.le_add_right _ _)

theorem fixed (test : CheckedTable) (N : Catalog V)
    (conn : G.Connected) (openEdge : ∃ x e, G.I x e ∧ S e)
    (p : G.Proper f) (opt : G.OffOptimal S M f) :
    ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f ∧ (∀ e, S e → g e = f e) ∧
      ∀ ⦃x d e⦄, G.I x d → G.I x e → S d → g e ≠ none := by
  have ord := opt.ordinary p
  obtain ⟨min,same⟩ := minimum N p opt
  have solve := Rooted.solve test (N.sum (N.product M)) (M.sum (N.product M))
    (rooted conn openEdge)
  obtain ⟨g,pg,c,pin⟩ := solve _ min
  rw [same] at c
  exact ⟨_,restored ord pg pin,Nat.le_trans (cost ord N M g) c,fun _ h => saved h,
    fun _ _ _ j i h b => on_border ord pg b i _ j h⟩

#print axioms fixed
end Split
end Network.Net
