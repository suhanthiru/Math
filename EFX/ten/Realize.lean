/- If the ledger matches an incoming pattern, utility transport realizes
   every contextual inequality of its verified refutation. -/
import Layout
open Ten Ten.Semantics Ten.Exchange Ten.Source Ten.Rename Ten.Pattern Ten.Select
namespace Ten.Layout

variable {x : Allocation} {w : Weights} {π : List Nat} {s : State}
variable {ρ : Bij N} {pred part : Nat → Nat} {p : Bij goods}

theorem label {t : Nat} (fix : p.f 512 = 512) (ht : t < 512) :
    img p (512 + t) = 512 + img p t := by
  have e := or_sum (img_lt p _) (img_lt p _) (img_apart p (last_apart _ ht))
  rw [← last_sum t ht,img_union,e,img_single p (by decide : 512 ∈ goods),fix]

theorem arranged (h : Maximal w x π) (free : LastFree x) (a : Arrows (scores w) x pred part)
    (geo : Geometry s) (m : Presents s ρ x pred part) :
    ∃ p : Bij goods, Rel ρ p x s.old ∧ (0 < s.tags.size → p.f 512 = 512) ∧
      (∀ j, j ∈ N → Sorted (scores w) (ρ.f (s.observer j)) (s.old j) p.f) ∧
      (∀ j, j ∈ N → s.claim j → img p (front s j) = part (ρ.f j)) := by
  obtain ⟨fs,loc⟩ := localized h a geo m
  obtain ⟨p,rel,agree,fix⟩ := assemble h free ρ geo.legalOld m.size fs (fun j hj => (loc j hj).1)
  refine ⟨p,rel,fun d => fix geo.free (geo.count d),?_,?_⟩
  · intro j hj g hg t ht lt
    rw [agree _ hj g hg,agree _ hj t ht]
    exact (loc j hj).2.1 g hg t ht lt
  · intro j hj c
    have fit := (loc j hj).2.2 c
    have hx := bounded h.valid _ (ρ.fwd j hj)
    have sub := (claimed a m hj c).part
    apply fit.eq_img (Nat.lt_of_le_of_lt (sub.le hx) hx)
    intro g hg
    exact agree j hj g (item_iff.mpr ⟨(item_iff.mp hg).1,(item_iff.mp hg).2.trans (geo.sub j hj c)⟩)

theorem positions (geo : Geometry s) (rel : Rel ρ p x s.old) {i j : Nat}
    (hi : i ∈ N) (hj : j ∈ N) :
    scores (pull ρ p w) i (s.old j) = scores w (ρ.f i) (x (ρ.f j)) := by
  rw [pull_score ρ p w hi _ (bounded geo.legalOld j hj),rel j hj]

theorem realizes (h : Maximal w x N) (free : LastFree x) (a : Arrows (scores w) x pred part)
    (geo : Geometry s) (m : Presents s ρ x pred part) :
    ∃ v : Weights, Maximal v s.old (N.map ρ.r) ∧ Fits s (scores v) := by
  obtain ⟨p,rel,fix,sort,prefixes⟩ := arranged h free a geo m
  have new := transport ρ p h geo.legalOld rel
  have pos : ∀ {i j : Nat}, i ∈ N → j ∈ N →
      scores (pull ρ p w) i (s.old j) = scores w (ρ.f i) (x (ρ.f j)) :=
    fun hi hj => positions geo rel hi hj
  refine ⟨_,new,new.old,?_,?_,?_,?_,?_⟩
  · intro _ j hj g hg t ht lt
    have hi := geo.observer _ hj
    rw [pull_one ρ p w hi (item_iff.mp ht).1,pull_one ρ p w hi (item_iff.mp hg).1]
    exact sort _ hj g hg t ht lt
  · intro j hj inCycle tag0
    have hi := geo.prev j hj inCycle
    rw [pos hi hi,pos hi hj,m.owner j hj inCycle]
    exact (a _ (ρ.fwd j hj)).ordinary ((m.tag j hj inCycle).symm.trans tag0)
  · intro j hj c
    have hi := geo.prev j hj c.1
    have small : front s j < 512 := Nat.lt_of_le_of_lt
      ((geo.sub j hj c).le (bounded geo.legalOld _ hj)) (geo.free _ hj)
    have last := fix (Nat.lt_of_le_of_lt (Nat.zero_le _) c.1)
    rw [pos hi hi,geo.parcel j hj c,pull_score ρ p w hi (512 + front s j) (Nat.add_lt_add_left small 512),label last small,
      prefixes _ hj c]
    exact (claimed a m hj c).wins
  · intro j hj c i hi _
    rw [pos hi hj,pos hi hi]
    exact (claimed a m hj c).quiet _ (ρ.fwd _ hi)
  · intro j hj c t ht under less i hi
    have hit := img_under p (under_and.mpr under)
    rw [rel _ hj] at hit
    have lt : pop (img p t) < pop (part (ρ.f j)) := by
      rw [img_pop p _ (by omega),← m.tag j hj c.1]
      exact less
    have last := fix (Nat.lt_of_le_of_lt (Nat.zero_le _) c.1)
    rw [pos hi hi,pull_score ρ p w hi _ (by omega),label last ht]
    exact (claimed a m hj c).least _ hit lt _ (ρ.fwd i hi)

theorem contradiction_from_case (h : Maximal w x N) (free : LastFree x)
    (a : Arrows (scores w) x pred part) (geo : Geometry s) (m : Presents s ρ x pred part)
    (ls : List Line) (ok : checks s ls = true) : False := by
  obtain ⟨v,hm,fits⟩ := realizes h free a geo m
  exact cycle_excluded hm.weights hm.generic fits (order_full ρ) ls ok hm.stop

#print axioms contradiction_from_case
end Ten.Layout
