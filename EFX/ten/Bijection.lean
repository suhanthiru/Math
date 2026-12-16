/- A permutation on goods acts on ten-bit masks. We prove the needed
   identities even though the replayer never constructs a permutation. -/
import Source
open Ten Ten.Semantics Ten.Exchange Ten.Source
namespace Ten.Rename

structure Bij (S : List Nat) where
  f : Nat → Nat
  r : Nat → Nat
  fwd : ∀ g, g ∈ S → f g ∈ S
  rev : ∀ g, g ∈ S → r g ∈ S
  rf : ∀ g, g ∈ S → r (f g) = g
  fr : ∀ g, g ∈ S → f (r g) = g

variable {S : List Nat}

def Bij.inv (p : Bij S) : Bij S := ⟨p.r,p.f,p.rev,p.fwd,p.fr,p.rf⟩
def ident (S : List Nat) : Bij S :=
  ⟨id,id,fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl⟩
theorem Bij.inj (p : Bij S) {g h : Nat} (hg : g ∈ S) (hh : h ∈ S)
    (e : p.f g = p.f h) : g = h := by
  rw [← p.rf g hg,← p.rf h hh,e]

theorem atom {g h : Nat} (hg : g ∈ goods) (hh : h ∈ goods) :
    g ∈ items h ↔ g = h := by
  obtain ⟨n,rfl⟩ := singleton hg
  obtain ⟨m,rfl⟩ := singleton hh
  constructor
  · intro hm
    have eq := (bit_under _ _).mp (item_iff.mp hm).2
    have ne : n = m := by simpa only [powbit,decide_eq_true_eq] using eq
    rw [ne]
  · intro he
    exact item_iff.mpr ⟨hg,by rw [he]; exact Under.refl _⟩

theorem in_union {a b g : Nat} :
    g ∈ items (a ||| b) ↔ g ∈ items a ∨ g ∈ items b := by
  constructor
  · intro h
    obtain ⟨hs,hu⟩ := item_iff.mp h
    obtain ⟨n,rfl⟩ := singleton hs
    have m := (bit_under _ _).mp hu
    rw [Nat.testBit_or] at m
    rcases eitherB m with m|m
    · exact .inl (item_iff.mpr ⟨hs,(bit_under _ _).mpr m⟩)
    · exact .inr (item_iff.mpr ⟨hs,(bit_under _ _).mpr m⟩)
  · rintro (h|h)
    · exact item_iff.mpr ⟨(item_iff.mp h).1,(item_iff.mp h).2.trans (left_under _ _)⟩
    · exact item_iff.mpr ⟨(item_iff.mp h).1,(item_iff.mp h).2.trans (right_under _ _)⟩

theorem smallbit {a k : Nat} (ha : a < 1024) (hk : a.testBit k = true) : 2^k ∈ goods := by
  have hlt : k < 10 := by
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.not_le.mpr ha (Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1 < 2) h)
      (Nat.testBit_implies_ge hk))
  have mem : k ∈ List.range 10 := by
    change k ∈ [0,1,2,3,4,5,6,7,8,9]
    simp only [List.mem_cons,List.not_mem_nil]; omega
  exact List.mem_map.mpr ⟨k,mem,rfl⟩

theorem under_items {a b : Nat} (ha : a < 1024)
    (h : ∀ g, g ∈ items a → g ∈ items b) : Under a b := by
  intro k hk
  exact (bit_under _ _).mp (item_iff.mp (h _ (item_iff.mpr
    ⟨smallbit ha hk,(bit_under _ _).mpr hk⟩))).2

theorem mask_ext {a b : Nat} (ha : a < 1024) (hb : b < 1024)
    (h : ∀ g, g ∈ items a ↔ g ∈ items b) : a = b := by
  have l := under_items ha (fun g => (h g).mp)
  have r := under_items hb (fun g => (h g).mpr)
  exact Nat.le_antisymm (l.le hb) (r.le ha)

theorem Apart.out {a b g : Nat} (h : Apart a b) (m : g ∈ items a) : g ∉ items b := by
  intro n
  obtain ⟨k,rfl⟩ := singleton (item_iff.mp m).1
  exact h k ((bit_under _ _).mp (item_iff.mp m).2) ((bit_under _ _).mp (item_iff.mp n).2)

theorem apart_items {a b : Nat} (ha : a < 1024)
    (h : ∀ g, g ∈ items a → g ∉ items b) : Apart a b := by
  intro k hk hb
  exact h _ (item_iff.mpr ⟨smallbit ha hk,(bit_under _ _).mpr hk⟩)
            (item_iff.mpr ⟨smallbit ha hk,(bit_under _ _).mpr hb⟩)

theorem in_delete {a g t : Nat} (ha : a < 1024) (hg : g ∈ items a) :
    t ∈ items (a-g) ↔ t ∈ items a ∧ t ≠ g := by
  obtain ⟨sub,ap,eq,_⟩ := delete_split ha hg
  constructor
  · intro m
    have hs := (item_iff.mp m).1
    refine ⟨item_iff.mpr ⟨hs,(item_iff.mp m).2.trans sub⟩,?_⟩
    intro e; subst t
    exact Apart.out ap m ((atom hs hs).mpr rfl)
  · rintro ⟨m,ne⟩
    have hs := (item_iff.mp m).1
    rw [← eq] at m
    exact (in_union.mp m).resolve_right (fun h => ne ((atom hs (item_iff.mp hg).1).mp h))

def merge : List Nat → Nat
  | [] => 0
  | h::t => h ||| merge t

theorem merged (xs : List Nat) (ok : ∀ g, g ∈ xs → g ∈ goods) :
    merge xs < 1024 ∧ ∀ g, g ∈ items (merge xs) ↔ g ∈ xs := by
  induction xs with
  | nil =>
    refine ⟨by decide,?_⟩
    have e : items (merge []) = [] := by decide
    simp [e]
  | cons t ts ih =>
    have ht := ok t (by simp)
    obtain ⟨b,m⟩ := ih (fun g hg => ok g (by simp [hg]))
    refine ⟨Nat.or_lt_two_pow (n:=10) (one_info ht).2.1 b,?_⟩
    intro g
    rw [merge,in_union,m,List.mem_cons]
    constructor
    · rintro (f|f)
      · exact .inl ((atom (item_iff.mp f).1 ht).mp f)
      · exact .inr f
    · rintro (rfl|f)
      · exact .inl ((atom ht ht).mpr rfl)
      · exact .inr f

variable (p : Bij goods)

def img (a : Nat) := merge ((items a).map p.f)

theorem img_props (a : Nat) : img p a < 1024 ∧
    ∀ g, g ∈ items (img p a) ↔ ∃ h, h ∈ items a ∧ p.f h = g := by
  have ok : ∀ g, g ∈ (items a).map p.f → g ∈ goods := by
    intro g hg
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
    exact p.fwd t (item_iff.mp ht).1
  exact ⟨(merged _ ok).1,fun g => ((merged _ ok).2 g).trans List.mem_map⟩

theorem img_lt (a : Nat) : img p a < 1024 := (img_props p a).1
theorem img_mem {g a : Nat} (hg : g ∈ goods) :
    p.f g ∈ items (img p a) ↔ g ∈ items a := by
  rw [(img_props p a).2]
  constructor
  · rintro ⟨t,ht,eq⟩
    rw [← p.inj (item_iff.mp ht).1 hg eq]; exact ht
  · exact fun h => ⟨g,h,rfl⟩

theorem img_inj {a b : Nat} (ha : a < 1024) (hb : b < 1024) (e : img p a = img p b) :
    a = b := by
  apply mask_ext ha hb
  intro g
  by_cases hg : g ∈ goods
  · rw [← img_mem p hg,← img_mem p hg (a:=b),e]
  · exact ⟨fun h => False.elim (hg (item_iff.mp h).1),fun h => False.elim (hg (item_iff.mp h).1)⟩

theorem img_under {a b : Nat} (h : Under a b) : Under (img p a) (img p b) := by
  apply under_items (img_lt _ _)
  intro g m
  obtain ⟨t,ht,rfl⟩ := ((img_props p a).2 g).mp m
  exact (img_mem p (item_iff.mp ht).1).mpr (item_iff.mpr
    ⟨(item_iff.mp ht).1,(item_iff.mp ht).2.trans h⟩)

theorem img_apart {a b : Nat} (h : Apart a b) : Apart (img p a) (img p b) := by
  apply apart_items (img_lt _ _)
  intro g m n
  obtain ⟨t,ht,rfl⟩ := ((img_props p a).2 g).mp m
  exact Apart.out h ht ((img_mem p (item_iff.mp ht).1).mp n)

theorem img_zero : img p 0 = 0 := by
  have e : items 0 = [] := by decide
  simp [img,e,merge]

theorem img_single {g : Nat} (hg : g ∈ goods) : img p g = p.f g := by
  have hs := p.fwd g hg
  apply mask_ext (img_lt _ _) (one_info hs).2.1
  intro t
  rw [(img_props p g).2]
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [(atom (item_iff.mp ht).1 hg).mp ht]; exact (atom hs hs).mpr rfl
  · intro h
    exact ⟨g,(atom hg hg).mpr rfl,((atom (item_iff.mp h).1 hs).mp h).symm⟩

theorem img_union (a b : Nat) : img p (a ||| b) = img p a ||| img p b := by
  apply mask_ext (img_lt _ _) (Nat.or_lt_two_pow (n:=10) (img_lt _ _) (img_lt _ _))
  intro g
  rw [(img_props p _).2,in_union,(img_props p _).2,(img_props p _).2]
  simp only [in_union]
  constructor
  · rintro ⟨t,h,rfl⟩
    rcases h with m|m
    · exact .inl ⟨t,m,rfl⟩
    · exact .inr ⟨t,m,rfl⟩
  · rintro (⟨t,m,rfl⟩|⟨t,m,rfl⟩)
    · exact ⟨t,.inl m,rfl⟩
    · exact ⟨t,.inr m,rfl⟩

theorem img_delete {a g : Nat} (ha : a < 1024) (hg : g ∈ items a) :
    img p (a-g) = img p a - p.f g := by
  have hs := (item_iff.mp hg).1
  obtain ⟨_,ap,eq,_⟩ := delete_split ha hg
  have h := img_union p (a-g) g
  rw [eq,or_sum (img_lt _ _) (img_lt _ _) (img_apart p ap),img_single p hs] at h
  rw [h,Nat.add_sub_cancel]

theorem take_item {a : Nat} (ha : a < 1024) (h : a ≠ 0) : ∃ g, g ∈ items a := by
  have hp : 0 < (items a).length := positive_pop ha h
  exact ⟨(items a).get ⟨0,hp⟩,List.mem_iff_get.mpr ⟨⟨0,hp⟩,rfl⟩⟩

theorem img_pop (a : Nat) (ha : a < 1024) : pop (img p a) = pop a := by
  induction a using Nat.strongInductionOn with
  | ind a ih =>
    by_cases e : a = 0
    · rw [e,img_zero]
    obtain ⟨g,hg⟩ := take_item ha e
    have hs := (item_iff.mp hg).1
    have lt : a-g < a := Nat.sub_lt (Nat.pos_of_ne_zero e) (one_info hs).1
    have r := (delete_split ha hg).2.2.2
    have s := (delete_split (img_lt p a) ((img_mem p hs).mpr hg)).2.2.2
    rw [← img_delete p ha hg,ih _ lt (Nat.lt_trans lt ha),← r] at s
    exact s
#print axioms img_pop
end Ten.Rename
