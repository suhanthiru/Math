/- Transport lexicographic maximality between arbitrary names and the
   canonical blocks in the finite checker. -/
import Packing
import Rescore
open Ten Ten.Semantics Ten.Exchange Ten.Source Ten.Pattern
namespace Ten.Rename

variable (ρ : Bij N) (p : Bij goods)
variable {x y z t : Allocation} {w : Weights} {π : List Nat}

def relabel (x : Allocation) : Allocation := fun j => img p.inv (x (ρ.f j))

def Rel (x y : Allocation) : Prop := ∀ j, j ∈ N → img p (y j) = x (ρ.f j)

theorem valid (hx : legal x = true) : legal (relabel ρ p x) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨decide_eq_true (img_lt _ _),List.all_eq_true.mpr ?_⟩
  intro j hj
  by_cases eq : i = j
  · simp [eq]
  · have ne : ρ.f i ≠ ρ.f j := fun h => eq (ρ.inj hi hj h)
    apply (Bool.or_eq_true _ _).mpr
    exact .inr ((beq_iff_eq _ _).mpr (apart_mask.mp
      (img_apart p.inv (disjoint hx (ρ.fwd _ hi) (ρ.fwd _ hj) ne))))

theorem rel_pull (hx : legal x = true) : Rel ρ p x (relabel ρ p x) :=
  fun j hj => undo p _ (bounded hx _ (ρ.fwd j hj))

theorem rel_push (y : Allocation) : Rel ρ p (relabel ρ.inv p.inv y) y := by
  intro j hj
  change img p (y j) = img p (y (ρ.r (ρ.f j)))
  rw [ρ.rf j hj]

theorem preserve_efx (r : Rel ρ p x y) (hy : legal y = true) :
    EFX (scores (pull ρ p w)) y ↔ EFX (scores w) x := by
  constructor
  · intro ef i hi j hj ne g hg
    have hi' := ρ.rev i hi
    have hj' := ρ.rev j hj
    have ne' := fun h => ne (ρ.inv.inj hi hj h)
    have mem := p.rev g (item_iff.mp hg).1
    have gm : p.r g ∈ items (y (ρ.r j)) := by
      rw [← img_mem p mem,r _ hj',ρ.fr _ hj,p.fr _ (item_iff.mp hg).1]
      exact hg
    have q := ef _ hi' _ hj' ne' _ gm
    have sublt : y (ρ.r j) - p.r g < 1024 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (bounded hy _ hj')
    rw [pull_score ρ p w hi' _ sublt,pull_score ρ p w hi' _ (bounded hy _ hi'),
        img_delete p (bounded hy _ hj') gm,r _ hj',r _ hi',ρ.fr _ hj,ρ.fr _ hi,p.fr _ (item_iff.mp hg).1] at q
    exact q
  · intro ef i hi j hj ne g hg
    have gm := (img_mem p (item_iff.mp hg).1).mpr hg
    rw [r _ hj] at gm
    have sublt : y j - g < 1024 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (bounded hy _ hj)
    rw [pull_score ρ p w hi _ sublt,pull_score ρ p w hi _ (bounded hy _ hi),
        img_delete p (bounded hy _ hj) hg,r _ hj,r _ hi]
    exact ef _ (ρ.fwd _ hi) _ (ρ.fwd _ hj) (fun h => ne (ρ.inj hi hj h)) _ gm

theorem preserve_filled (r : Rel ρ p x y) (hx : legal x = true) (hy : legal y = true)
    (full : filled y = true) : filled x = true := by
  apply (filled_iff hx).mpr
  intro g hg
  obtain ⟨i,hi,mem⟩ := (filled_iff hy).mp full _ (p.rev g hg)
  have h := (img_mem p (p.rev g hg)).mpr mem
  rw [r i hi,p.fr g hg] at h
  exact ⟨ρ.f i,ρ.fwd _ hi,h⟩

theorem map_order (ord : ∀ i, i ∈ π ↔ i ∈ N) :
    ∀ i, i ∈ π.map ρ.r ↔ i ∈ N := by
  intro i
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact ρ.rev j ((ord j).mp hj)
  · intro hi
    exact List.mem_map.mpr ⟨ρ.f i,(ord _).mpr (ρ.fwd i hi),ρ.rf i hi⟩

theorem preserve_gain (r : Rel ρ p x y) (s : Rel ρ p z t)
    (hy : legal y = true) (ht : legal t = true) (ord : ∀ i, i ∈ π → i ∈ N)
    (gain : improves (scores (pull ρ p w)) y t (π.map ρ.r)) :
    improves (scores w) x z π := by
  induction π with
  | nil => simp [improves] at gain
  | cons j js ih =>
    have hj := ord j (by simp)
    have hm := ρ.rev _ hj
    have rj := r _ hm
    have sj := s _ hm
    rw [ρ.fr j hj] at rj sj
    by_cases e : x j = z j
    · have eq := img_inj p (bounded hy _ hm) (bounded ht _ hm) (rj.trans (e.trans sj.symm))
      have g : improves (scores (pull ρ p w)) y t (js.map ρ.r) := by
        simpa [improves,change,eq] using gain
      have q := ih (fun i hi => ord i (by simp [hi])) g
      simpa [improves,change,e] using q
    · have ne : y (ρ.r j) ≠ t (ρ.r j) := by
        intro h
        rw [← rj,← sj,h] at e
        contradiction
      obtain ⟨i,m,gt⟩ := gain
      have ei : ρ.r j = i := by simpa [change,ne] using m
      subst i
      rw [pull_score ρ p w hm _ (bounded hy _ hm),pull_score ρ p w hm _ (bounded ht _ hm),
          rj,sj,ρ.fr j hj] at gt
      exact ⟨j,by simp [change,e],gt⟩

theorem transport (h : Maximal w x π) (hy : legal y = true) (r : Rel ρ p x y) :
    Maximal (pull ρ p w) y (π.map ρ.r) := by
  refine ⟨pull_pos _ _ _ h.weights,pull_distinct _ _ _ h.generic,hy,
    (preserve_efx ρ p r hy).mpr h.old,map_order ρ h.order,?_⟩
  intro t ht et
  have hz := valid ρ.inv p.inv ht
  have s := rel_push ρ p t
  have stop := h.stop _ hz ((preserve_efx ρ p s ht).mp et)
  constructor
  · cases full : filled t with
    | false => rfl
    | true =>
      have eq := preserve_filled ρ p s hz ht full
      simp [stop.1] at eq
  · exact fun g => stop.2 (preserve_gain ρ p r s hy ht (fun i => (h.order i).mp) g)

def is_order (π : List Nat) : Bool :=
  (List.range 24).any (fun k => (k < 24) && (π == ords[k]!.toList))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem order_table :
    (N.all fun a => N.all fun b => N.all fun c => N.all fun d =>
       a == b || a == c || a == d || b == c || b == d || c == d ||
       is_order [a,b,c,d]) = true := by decide

theorem order_full : Order (N.map ρ.r) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp order_table _ (ρ.rev 0 (by decide))) _ (ρ.rev 1 (by decide))) _
      (ρ.rev 2 (by decide))) _ (ρ.rev 3 (by decide))
  have bad : ∀ a, a ∈ N → ∀ b, b ∈ N → a ≠ b → ρ.r a ≠ ρ.r b :=
    fun _ ha _ hb ne m => ne (ρ.inv.inj ha hb m)
  have h' : is_order (N.map ρ.r) = true := by
    simpa [N,bad 0 (by decide) 1 (by decide) (by decide),
       bad 0 (by decide) 2 (by decide) (by decide),bad 0 (by decide) 3 (by decide) (by decide),
       bad 1 (by decide) 2 (by decide) (by decide),bad 1 (by decide) 3 (by decide) (by decide),
       bad 2 (by decide) 3 (by decide) (by decide)] using h
  obtain ⟨k,mem,ok⟩ := List.any_eq_true.mp h'
  exact ⟨map_order ρ (fun _ => Iff.rfl), k,mem,of_decide_eq_true (both ok).1,
    (beq_iff_eq _ _).mp (both ok).2⟩

#print axioms transport
#print axioms order_full
end Ten.Rename
