/- Construct decreasing bijections on equal-size blocks. -/
import Top
open Ten Ten.Semantics Ten.Exchange Ten.Source Ten.Rename
namespace Ten.Select

structure Match (a b : Nat) (f : Nat → Nat) : Prop where
  into : ∀ g, g ∈ items a → f g ∈ items b
  inj : ∀ g, g ∈ items a → ∀ h, h ∈ items a → f g = f h → g = h
  onto : ∀ t, t ∈ items b → ∃ g, g ∈ items a ∧ f g = t

variable {a b c d : Nat} {f k : Nat → Nat}

def glue (a : Nat) (f k : Nat → Nat) := fun t => if t ∈ items a then f t else k t

theorem glue_l {g : Nat} (h : g ∈ items a) : glue a f k g = f g := if_pos h

theorem glue_r {g : Nat} (ap : Apart a c) (h : g ∈ items c) :
    glue a f k g = k g := if_neg (Apart.out ap.symm h)

theorem Match.join (m : Match a b f) (n : Match c d k) (ac : Apart a c) (bd : Apart b d) :
    Match (a ||| c) (b ||| d) (glue a f k) := by
  constructor
  · intro g hg
    apply in_union.mpr
    rcases in_union.mp hg with h|h
    · rw [glue_l h]; exact .inl (m.into _ h)
    · rw [glue_r ac h]; exact .inr (n.into _ h)
  · intro g hg t ht eq
    rcases in_union.mp hg with l|l <;> rcases in_union.mp ht with r|r
    · rw [glue_l l,glue_l r] at eq; exact m.inj _ l _ r eq
    · rw [glue_l l,glue_r ac r] at eq
      have mem := m.into _ l
      rw [eq] at mem
      exact False.elim (Apart.out bd mem (n.into _ r))
    · rw [glue_r ac l,glue_l r] at eq
      have mem := n.into _ l
      rw [eq] at mem
      exact False.elim (Apart.out bd (m.into _ r) mem)
    · rw [glue_r ac l,glue_r ac r] at eq; exact n.inj _ l _ r eq
  · intro t ht
    rcases in_union.mp ht with h|h
    · obtain ⟨g,hg,rfl⟩ := m.onto _ h
      exact ⟨g,in_union.mpr (.inl hg),glue_l hg⟩
    · obtain ⟨g,hg,rfl⟩ := n.onto _ h
      exact ⟨g,in_union.mpr (.inr hg),glue_r ac hg⟩

theorem one_match {g t : Nat} (hg : g ∈ goods) (ht : t ∈ goods) :
    Match g t (fun _ => t) := by
  refine ⟨fun _ _ => (atom ht ht).mpr rfl,?_,?_⟩
  · intro x hx y hy _
    exact ((atom (item_iff.mp hx).1 hg).mp hx).trans ((atom (item_iff.mp hy).1 hg).mp hy).symm
  · intro b hb
    exact ⟨g,(atom hg hg).mpr rfl,((atom (item_iff.mp hb).1 ht).mp hb).symm⟩

def Sorted (u : Values) (i a : Nat) (f : Nat → Nat) : Prop :=
  ∀ g, g ∈ items a → ∀ h, h ∈ items a → g < h → u i (f h) < u i (f g)

theorem combine {u : Values} {i : Nat} (ac : Apart a c)
    (m : Match a b f) (n : Match c d k)
    (s : Sorted u i a f) (t : Sorted u i c k)
    (front : ∀ g, g ∈ items a → ∀ h, h ∈ items c → g < h)
    (better : ∀ g, g ∈ items b → ∀ h, h ∈ items d → u i h < u i g) :
    Sorted u i (a ||| c) (glue a f k) := by
  intro g hg h hh lt
  rcases in_union.mp hg with l|l <;> rcases in_union.mp hh with r|r
  · rw [glue_l l,glue_l r]; exact s g l h r lt
  · rw [glue_l l,glue_r ac r]; exact better _ (m.into g l) _ (n.into h r)
  · exact False.elim (Nat.not_le.mpr lt (Nat.le_of_lt (front h r g l)))
  · rw [glue_r ac l,glue_r ac r]; exact t g l h r lt

theorem atom_sorted (u : Values) (i : Nat) {g : Nat} (hg : g ∈ goods) (f : Nat → Nat) :
    Sorted u i g f := by
  intro x hx y hy lt
  rw [(atom (item_iff.mp hx).1 hg).mp hx,(atom (item_iff.mp hy).1 hg).mp hy] at lt
  exact False.elim (Nat.lt_irrefl _ lt)

theorem union_rev (a b : Nat) : a ||| b = b ||| a := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp [Nat.testBit_or,Bool.or_comm]

theorem matching {w : Weights} (hw : ∀ g, 0 ≤ w g) (hd : distinct (scores w))
    {i : Nat} (hi : i ∈ N) (ha : a < 1024) (hb : b < 1024) (eq : pop a = pop b) :
    ∃ f, Match a b f ∧ Sorted (scores w) i a f := by
  induction a using Nat.strongInductionOn generalizing b with
  | ind a ih =>
    by_cases e : a = 0
    · subst a
      have nil : items 0 = [] := by decide
      have eb : b = 0 := by
        apply Classical.byContradiction
        intro ne
        have h := positive_pop hb ne
        rw [← eq,show pop 0 = 0 by decide] at h
        contradiction
      subst b
      exact ⟨id,⟨fun _ h => h,fun _ _ _ _ he => he,fun g m => ⟨g,m,rfl⟩⟩,
        fun g m => False.elim (by rw [nil] at m; contradiction)⟩
    have ne : b ≠ 0 := by
      intro e'
      have h := positive_pop ha e
      rw [eq,e',show pop 0 = 0 by decide] at h
      contradiction
    obtain ⟨g,hg,min⟩ := least (fun g => g ∈ items a) id (take_item ha e)
    obtain ⟨t,ht,max⟩ := highest hw i (fun t => t ∈ items b) (take_item hb ne)
      (fun _ m => (one_info (item_iff.mp m).1).2.1)
    have hs := (item_iff.mp hg).1
    have ht' := (item_iff.mp ht).1
    obtain ⟨_,ag,ea,ca⟩ := delete_split ha hg
    obtain ⟨_,bt,eb,cb⟩ := delete_split hb ht
    have lt := Nat.sub_lt (Nat.pos_of_ne_zero e) (one_info hs).1
    have lt' := Nat.sub_lt (Nat.pos_of_ne_zero ne) (one_info ht').1
    obtain ⟨f,m,s⟩ := ih (a-g) lt (Nat.lt_trans lt ha) (Nat.lt_trans lt' hb) (by omega)
    have first : ∀ x, x ∈ items g → ∀ y, y ∈ items (a-g) → x < y := by
      intro x hx y hy
      rw [(atom (item_iff.mp hx).1 hs).mp hx]
      obtain ⟨mem,diff⟩ := (in_delete ha hg).mp hy
      exact Nat.lt_of_le_of_ne (min y mem) (Ne.symm diff)
    have high : ∀ x, x ∈ items t → ∀ y, y ∈ items (b-t) → scores w i y < scores w i x := by
      intro x hx y hy
      rw [(atom (item_iff.mp hx).1 ht').mp hx]
      obtain ⟨mem,diff⟩ := (in_delete hb ht).mp hy
      have le : scores w i y ≤ scores w i t := max y mem
      have d := hd i hi y t (one_info (item_iff.mp mem).1).2.1 (one_info ht').2.1 diff
      omega
    have one := one_match hs ht'
    have rel := one.join m ag.symm bt.symm
    have sort := combine ag.symm one m (atom_sorted (scores w) i hs _) s first high
    have ea' : g ||| (a-g) = a := by rw [union_rev,ea]
    have eb' : t ||| (b-t) = b := by rw [union_rev,eb]
    rw [ea',eb'] at rel
    rw [ea'] at sort
    exact ⟨_,rel,sort⟩

theorem match_full (m : Match 1023 1023 f) : ∃ p : Bij goods, p.f = f := by
  have into : ∀ g, g ∈ goods → f g ∈ goods := by
    intro g hg; rw [← all_items] at hg ⊢
    exact m.into g hg
  have rev : ∀ t, ∃ g, t ∈ goods → g ∈ goods ∧ f g = t := by
    intro t
    by_cases h : t ∈ goods
    · obtain ⟨g,hg,he⟩ := m.onto _ (by rw [all_items]; exact h)
      rw [all_items] at hg
      exact ⟨g,fun _ => ⟨hg,he⟩⟩
    · exact ⟨0,fun t' => False.elim (h t')⟩
  let r := fun t => Classical.choose (rev t)
  have back : ∀ t, t ∈ goods → r t ∈ goods ∧ f (r t) = t :=
    fun t => Classical.choose_spec (rev t)
  have rf : ∀ g, g ∈ goods → r (f g) = g := by
    intro g hg
    have h := back (f g) (into g hg)
    exact m.inj _ (by rw [all_items]; exact h.1) _ (by rw [all_items]; exact hg) h.2
  exact ⟨⟨f,r,into,fun _ ht => (back _ ht).1,rf,fun _ ht => (back _ ht).2⟩,rfl⟩

theorem Match.eq_img (m : Match a b f) (hb : b < 1024) (p : Bij goods)
    (eq : ∀ g, g ∈ items a → p.f g = f g) : img p a = b := by
  apply mask_ext (img_lt _ _) hb
  intro g
  rw [(img_props p _).2]
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [eq t ht]
    exact m.into _ ht
  · intro hg
    obtain ⟨t,ht,rfl⟩ := m.onto _ hg
    exact ⟨t,ht,eq _ ht⟩

#print axioms matching
#print axioms match_full
end Ten.Select
