/- Pull back the table of individual good values along two bijections.
   This proves the numerical part of relabelling, including deletion. -/
import Bijection
open Ten Ten.Semantics Ten.Exchange Ten.Source
namespace Ten.Rename

def seqs (s : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => s :: seqs (s+1) m

theorem seq_dot (k : Nat) (w : Weights) (s n : Nat) :
    dot (fun t => if t = k then 1 else 0) w (seqs s n) =
      if s ≤ k ∧ k < s+n then w k else 0 := by
  induction n generalizing s with
  | zero => simp [dot,seqs]; split <;> omega
  | succ n ih =>
    rw [seqs,dot,ih]
    by_cases e : s = k
    · subst s
      simp; split <;> split <;> omega
    · rw [if_neg e,Int.zero_mul,Int.zero_add]
      split <;> split <;> omega

theorem singleton_score (w : Weights) (i j : Nat) (hi : i ∈ N) (hj : j < 10) :
    scores w i (2^j) = w (10*i+j) := by
  have e : present i (2^j) = (fun t => if t = 10*i+j then 1 else 0) := by
    funext t
    simp only [present,powbit,decide_eq_true_eq]
    split <;> split <;> omega
  have hi' : i < 4 := by simp [N] at hi; omega
  unfold scores
  rw [e,show List.range 40 = seqs 0 40 by decide,seq_dot,if_pos (by omega)]

variable (ρ : Bij N) (p : Bij goods) (w : Weights)

def pull : Weights := fun k => scores w (ρ.f (k/10)) (p.f (2^(k%10)))

theorem pull_pos (hw : ∀ j, 0 ≤ w j) (k : Nat) : 0 ≤ pull ρ p w k :=
  scores_nonneg hw _ _

theorem pull_one {i g : Nat} (hi : i ∈ N) (hg : g ∈ goods) :
    scores (pull ρ p w) i g = scores w (ρ.f i) (p.f g) := by
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hg
  have hj : j < 10 := by
    have ok : (List.range 10).all (fun k => decide (k < 10)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp ok j mem)
  rw [singleton_score _ _ _ hi hj]
  unfold pull
  rw [show (10*i+j)/10 = i by omega,show (10*i+j)%10 = j by omega]

theorem pull_score {i : Nat} (hi : i ∈ N) (a : Nat) (ha : a < 1024) :
    scores (pull ρ p w) i a = scores w (ρ.f i) (img p a) := by
  induction a using Nat.strongInductionOn with
  | ind a ih =>
    by_cases e : a = 0
    · rw [e,img_zero,scores_zero,scores_zero]
    obtain ⟨g,hg⟩ := take_item ha e
    have hs := (item_iff.mp hg).1
    have lt : a-g < a := Nat.sub_lt (Nat.pos_of_ne_zero e) (one_info hs).1
    obtain ⟨_,ap,eq,_⟩ := delete_split ha hg
    have id₁ := score_add (pull ρ p w) i ap
    have id₂ := score_add w (ρ.f i) (img_apart p ap)
    rw [eq,ih _ lt (Nat.lt_trans lt ha),pull_one _ _ _ hi hs] at id₁
    rw [← img_union,eq,img_single p hs] at id₂
    exact id₁.trans id₂.symm

theorem pull_distinct (hd : distinct (scores w)) : distinct (scores (pull ρ p w)) := by
  intro i hi a b ha hb ne
  rw [pull_score _ _ _ hi a ha,pull_score _ _ _ hi b hb]
  exact hd _ (ρ.fwd _ hi) _ _ (img_lt _ _) (img_lt _ _) (fun h => ne (img_inj p ha hb h))

theorem undo (a : Nat) (ha : a < 1024) : img p (img p.inv a) = a := by
  apply mask_ext (img_lt _ _) ha
  intro g
  by_cases hg : g ∈ goods
  · have h := img_mem p (p.rev g hg) (a:=img p.inv a)
    rw [p.fr g hg] at h
    exact h.trans (img_mem p.inv hg)
  · exact ⟨fun h => False.elim (hg (item_iff.mp h).1),fun h => False.elim (hg (item_iff.mp h).1)⟩

#print axioms pull_score
end Ten.Rename
