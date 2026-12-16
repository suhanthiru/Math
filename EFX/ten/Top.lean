/- A claimant may take the most valuable old goods among all sets
   of the minimum successful cardinality. -/
import Packing
open Ten Ten.Semantics Ten.Exchange Ten.Source Ten.Rename
namespace Ten.Select

variable {x : Allocation} {w : Weights} {π : List Nat}

theorem highest (hw : ∀ g, 0 ≤ w g) (i : Nat) (pool : Nat → Prop)
    (has : ∃ b, pool b) (ok : ∀ b, pool b → b < 1024) :
    ∃ b, pool b ∧ ∀ c, pool c → scores w i c ≤ scores w i b := by
  let gap (b : Nat) := scores w i 1023 - scores w i b
  have pos : ∀ b, pool b → 0 ≤ gap b := by
    intro b hb
    have h := score_mono w hw i (all_under (ok b hb))
    simp only [gap]; omega
  obtain ⟨b,hb,min⟩ := least pool (fun b => (gap b).toNat) has
  refine ⟨b,hb,?_⟩
  intro c hc
  have e := Int.ofNat_le.mpr (min c hc)
  change ((gap b).toNat : Int) ≤ ((gap c).toNat : Int) at e
  rw [Int.toNat_of_nonneg (pos b hb),Int.toNat_of_nonneg (pos c hc)] at e
  simp only [gap] at e
  omega

def Top (u : Values) (i a r : Nat) : Prop :=
  ∀ g, g ∈ items r → ∀ t, t ∈ items (a ^^^ r) → u i t < u i g

structure Choice (u : Values) (x : Allocation) (j i r : Nat) : Prop where
  agent : i ∈ N
  other : i ≠ j
  part : Under r (x j)
  size : 0 < pop r ∧ pop r < pop (x j)
  wins : u i (x i) < u i (512+r)
  least : LeastAt u x j r
  quiet : Quiet u x j
  top : Top u i (x j) r

theorem top_swap (hd : distinct (scores w)) {i a b : Nat} (hi : i ∈ N)
    (ha : a < 1024) (sub : Under b a)
    (best : ∀ c, Under c a → pop c = pop b → scores w i c ≤ scores w i b) :
    Top (scores w) i a b := by
  have hb := Nat.lt_of_le_of_lt (sub.le ha) ha
  obtain ⟨left,no,_⟩ := partition sub
  intro g hg t ht
  obtain ⟨gs,_⟩ := item_iff.mp hg
  obtain ⟨ts,tu⟩ := item_iff.mp ht
  obtain ⟨sub',ap,eq,ct⟩ := delete_split hb hg
  have ne : t ≠ g := fun e => Apart.out no ht (e.symm ▸ hg)
  have valid := no.symm.small sub' tu
  have su : Under ((b - g) ||| t) a := by
    intro k hk
    rw [Nat.testBit_or] at hk
    rcases eitherB hk with m|m
    · exact sub k (sub' k m)
    · exact left k (tu k m)
  have card : pop ((b - g) ||| t) = pop b := by rw [pop_add valid,(one_info ts).2.2,←ct]
  have bound := best _ su card
  rw [score_add w i valid] at bound
  have same := score_add w i ap
  rw [eq] at same
  have diff := hd i hi t g (one_info ts).2.1 (one_info gs).2.1 ne
  omega

theorem choose (h : Maximal w x π) (free : LastFree x) (j : Nat) (hj : j ∈ N)
    (quiet : Quiet (scores w) x j) : ∃ i r, Choice (scores w) x j i r := by
  obtain ⟨i,r,C⟩ := claim h free j hj quiet
  let pool (b : Nat) := Under b (x j) ∧ pop b = pop r
  have ha := bounded h.valid j hj
  have ok : ∀ b, pool b → b < 1024 := fun _ hb => Nat.lt_of_le_of_lt (hb.1.le ha) ha
  obtain ⟨b,hb,best⟩ := highest h.weights i pool ⟨r,C.part,rfl⟩ ok
  have le : scores w i r ≤ scores w i b := best r ⟨C.part,rfl⟩
  have hr := Nat.lt_of_le_of_lt (C.part.le ha) (free j hj)
  have hb' := Nat.lt_of_le_of_lt (hb.1.le ha) (free j hj)
  refine ⟨i,b,C.agent,C.other,hb.1,by rw [hb.2]; exact C.size,?_,?_,quiet,?_⟩
  · have win := C.wins
    rw [← last_sum _ hr,score_add w i (last_apart _ hr)] at win
    rw [← last_sum _ hb',score_add w i (last_apart _ hb')]
    exact Int.lt_of_lt_of_le win (Int.add_le_add_left le _)
  · intro c hc lt
    rw [hb.2] at lt
    exact C.least c hc lt
  · exact top_swap h.generic C.agent ha hb.1 (fun c hc e => best c ⟨hc,e.trans hb.2⟩)

#print axioms choose
end Ten.Select
