/- Glue the four independent choices of within-block ordering and a
   matching of spare goods to form one global permutation. -/
import Match
import First
open Ten Ten.Semantics Ten.Source Ten.Exchange Ten.Rename
namespace Ten.Select

variable {x y : Allocation} {w : Weights} {π : List Nat}

theorem halves (hx : legal x = true) : Apart (x 0 ||| x 1) (x 2 ||| x 3) := by
  apply union_apart <;> apply disjoint hx <;> decide

def joint (y : Allocation) (f : Nat → Nat → Nat) :=
  glue (y 0 ||| y 1) (glue (y 0) (f 0) (f 1)) (glue (y 2) (f 2) (f 3))

theorem joint_match (hy : legal y = true) (hx : legal x = true)
    (f : Nat → Nat → Nat) (m : ∀ i, i ∈ N → Match (y i) (x i) (f i)) :
    Match (occupied y) (occupied x) (joint y f) := by
  have lo := (m 0 (by decide)).join (m 1 (by decide)) (disjoint hy (by decide) (by decide)
    (by decide)) (disjoint hx (by decide) (by decide) (by decide))
  have hi := (m 2 (by decide)).join (m 3 (by decide)) (disjoint hy (by decide) (by decide)
    (by decide)) (disjoint hx (by decide) (by decide) (by decide))
  exact lo.join hi (halves hy) (halves hx)

theorem joint_local (hy : legal y = true) (f : Nat → Nat → Nat)
    {i g : Nat} (hi : i ∈ N) (hg : g ∈ items (y i)) : joint y f g = f i g := by
  unfold joint
  simp [N] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · rw [glue_l (in_union.mpr (.inl hg)),glue_l hg]
  · rw [glue_l (in_union.mpr (.inr hg)),glue_r (disjoint hy (i:=0) (by decide)
        (by decide) (by decide)) hg]
  · rw [glue_r (halves hy) (in_union.mpr (.inl hg)),glue_l hg]
  · rw [glue_r (halves hy) (in_union.mpr (.inr hg)),glue_r (disjoint hy (i:=2)
        (by decide) (by decide) (by decide)) hg]

def by_agent (ρ : Bij N) (x : Allocation) : Allocation := fun j => x (ρ.f j)

theorem by_agent_legal (ρ : Bij N) (hx : legal x = true) : legal (by_agent ρ x) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨decide_eq_true (bounded hx _ (ρ.fwd i hi)),List.all_eq_true.mpr ?_⟩
  intro j hj
  by_cases eq : i = j
  · simp [eq]
  · apply (Bool.or_eq_true _ _).mpr
    exact .inr ((beq_iff_eq _ _).mpr (apart_mask.mp
      (disjoint hx (ρ.fwd _ hi) (ρ.fwd _ hj) (fun h => eq (ρ.inj hi hj h)))))

theorem assemble (h : Maximal w x π) (free : LastFree x) (ρ : Bij N)
    (hy : legal y = true) (size : ∀ j, j ∈ N → pop (y j) = pop (x (ρ.f j)))
    (f : Nat → Nat → Nat) (m : ∀ j, j ∈ N → Match (y j) (x (ρ.f j)) (f j)) :
    ∃ p : Bij goods, Rel ρ p x y ∧
      (∀ i, i ∈ N → ∀ g, g ∈ items (y i) → p.f g = f i g) ∧
      (LastFree y → pop (occupied y) = 9 → p.f 512 = 512) := by
  let a := by_agent ρ x
  have ha : legal a = true := by_agent_legal ρ h.valid
  have hfree : LastFree a := fun i hi => free _ (ρ.fwd _ hi)
  have same : pop (occupied y) = pop (occupied a) := by
    rw [occ_count hy,occ_count ha,size 0 (by decide),size 1 (by decide),
      size 2 (by decide),size 3 (by decide)]
    rfl
  obtain ⟨sy,dy,ey,cy⟩ := leftovers hy
  obtain ⟨sa,da,ea,ca⟩ := leftovers ha
  obtain ⟨k,mk,_⟩ := matching h.weights h.generic (i:=0) (by decide) sy sa (by omega)
  have blocks := joint_match hy ha f m
  have complete := mk.join blocks dy da
  rw [ey,ea] at complete
  obtain ⟨p,hp⟩ := match_full complete
  have agree : ∀ j, j ∈ N → ∀ g, g ∈ items (y j) → p.f g = f j g := by
    intro j hj g hg
    have mem := (occ_mem y g).mpr ⟨j,hj,hg⟩
    rw [hp,glue_r dy mem,joint_local hy f hj hg]
  refine ⟨p,?_,agree,?_⟩
  · intro j hj
    exact (m j hj).eq_img (bounded h.valid _ (ρ.fwd j hj)) p (agree j hj)
  · intro fy ny
    have a1 := spare_single ha hfree (same.symm.trans ny)
    have y1 := spare_single hy fy ny
    have mem : 512 ∈ items (spare y) := by rw [y1]; decide
    have goal := mk.into _ mem
    rw [a1] at goal
    rw [hp,glue_l mem]
    exact (atom (item_iff.mp goal).1 (by decide : 512 ∈ goods)).mp goal

theorem prefix_match (hw : ∀ g, 0 ≤ w g) (hd : distinct (scores w))
    {i a b s t : Nat} (hi : i ∈ N) (ha : a < 1024) (hb : b < 1024)
    (card : pop a = pop b) (sub : Under s a) (sub' : Under t b)
    (head : pop s = pop t)
    (front : ∀ g, g ∈ items s → ∀ h, h ∈ items (a ^^^ s) → g < h)
    (high : Top (scores w) i b t) :
    ∃ f, Match a b f ∧ Sorted (scores w) i a f ∧ Match s t f := by
  obtain ⟨l,d,e⟩ := partition sub
  obtain ⟨l',d',e'⟩ := partition sub'
  have c := pop_add d
  have c' := pop_add d'
  rw [e] at c
  rw [e'] at c'
  obtain ⟨f,m,o⟩ := matching hw hd hi (Nat.lt_of_le_of_lt (sub.le ha) ha)
    (Nat.lt_of_le_of_lt (sub'.le hb) hb) head
  obtain ⟨k,n,v⟩ := matching hw hd hi (Nat.lt_of_le_of_lt (l.le ha) ha)
    (Nat.lt_of_le_of_lt (l'.le hb) hb) (by omega)
  have whole := m.join n d.symm d'.symm
  have sort := combine d.symm m n o v front high
  have u : s ||| (a ^^^ s) = a := (union_rev _ _).trans e
  have u' : t ||| (b ^^^ t) = b := (union_rev _ _).trans e'
  rw [u,u'] at whole
  rw [u] at sort
  refine ⟨_,whole,sort,?_,?_,?_⟩
  · intro g hg; rw [glue_l hg]; exact m.into _ hg
  · intro g hg j hj eq
    rw [glue_l hg,glue_l hj] at eq
    exact m.inj _ hg _ hj eq
  · intro j hj
    obtain ⟨g,hg,rfl⟩ := m.onto _ hj
    exact ⟨g,hg,glue_l hg⟩

#print axioms assemble
#print axioms prefix_match
end Ten.Select
