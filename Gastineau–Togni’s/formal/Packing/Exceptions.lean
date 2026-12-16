import Packing.Incidence

/-! The named graphs have no pair of edges at line-graph distance
four. A direct search with one common bit for the single possible
special edge gives both negative results. The kernel performs all
finite evaluations. -/
namespace Packing.Local

def IsPacking (g : Graph) (f : Edge → Nat) : Prop :=
  (∀ e ∈ g, f e < 4) ∧ ∀ e ∈ g, ∀ d ∈ g, e ≠ d →
    pairOK g (e,f e) (d,f d) = true

def smallDiameter (g : Graph) : Bool :=
  g.all fun e => g.all fun d => !(pairOK g (e,3) (d,3))

def slot (e : Edge) (c : Nat) : Nat := if c == 3 then 8 else ink (e,c)

theorem slots {g : Graph} {f : Edge → Nat} (ok : IsPacking g f)
    (diam : smallDiameter g = true) {e d : Edge} (he : e ∈ g) (hd : d ∈ g) (ne : e ≠ d) :
    Clear (slot e (f e)) (slot d (f d)) := by
  have x := ok.1 e he
  have y := ok.1 d hd
  have h := ok.2 e he d hd ne
  have short := List.all_eq_true.mp (List.all_eq_true.mp diam e he) d hd
  have diff : f e ≠ f d ∨ disjoint e d = true := by
    by_cases eq : f e = f d
    · by_cases is : f d = 3
      · simp only [eq,is] at h
        simp [h] at short
      exact .inr (by simpa [pairOK,eq,is] using h)
    exact .inl eq
  clear h
  have eights : ∀ i, (8 : Nat).testBit i = true ↔ 3 = i := by
    intro i
    rw [show (8:Nat) = 2^3 by decide,Nat.testBit_two_pow]
    simp
  simp only [disjoint,touches,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne] at diff
  rw [Clear.iff]
  intro i ei di
  by_cases a : f e = 3
  · by_cases b : f d = 3
    · have h := ok.2 e he d hd ne
      simp only [a,b] at h
      simp [h] at short
    simp [slot,a,eights] at ei
    simp [slot,b,bit] at di
    omega
  simp [slot,a,bit] at ei
  by_cases b : f d = 3
  · simp [slot,b,eights] at di
    omega
  simp [slot,b,bit] at di
  omega

def tryEdges : Graph → Nat → Bool
  | [], _ => true
  | e :: rest, used => (List.range 4).any fun a =>
    (slot e a &&& used) == 0 && tryEdges rest (used ||| slot e a)

theorem accepts {g : Graph} {f : Edge → Nat} (ok : IsPacking g f)
    (diam : smallDiameter g = true) (todo : Graph) (used : Nat)
    (sub : ∀ e ∈ todo, e ∈ g)
    (avail : ∀ e ∈ todo, Clear (slot e (f e)) used)
    (nd : todo.Nodup) : tryEdges todo used = true := by
  induction todo generalizing used with
  | nil => rfl
  | cons e todo ih =>
    have eg := sub e (by simp)
    rw [tryEdges,List.any_eq_true]
    refine ⟨f e,List.mem_range.mpr (ok.1 e eg),?_⟩
    rw [Bool.and_eq_true,beq_iff_eq]
    obtain ⟨hn,nd'⟩ := List.nodup_cons.mp nd
    refine ⟨avail e (by simp),ih _ (fun x hx => sub x (.tail _ hx)) ?_ nd'⟩
    intro x hx
    exact clear_or.mpr ⟨avail _ (.tail _ hx),slots ok diam (sub x (.tail _ hx)) eg
      (fun eq => hn (eq ▸ hx))⟩

theorem refute (g order : Graph) (nd : order.Nodup)
    (sub : ∀ e ∈ order, e ∈ g) (diam : smallDiameter g = true)
    (no : tryEdges order 0 = false) : ¬ ∃ f, IsPacking g f := by
  rintro ⟨f,ok⟩
  have yes := accepts ok diam order 0 sub (by simp [Clear]) nd
  rw [no] at yes
  contradiction

set_option maxRecDepth 32768
set_option maxHeartbeats 300000000

theorem petersen : ¬ ∃ f, IsPacking P f := by
  apply refute P (sortEdges P)
  · decide +kernel
  · exact fun e h => List.contains_iff_mem.mp
      (List.all_eq_true.mp (show (sortEdges P).all P.contains = true by decide +kernel) e h)
  · decide +kernel
  · decide +kernel

-- Visit the expanded triangle first to shorten the search.
def Torder : Graph :=
  [(10,11),(0,10),(0,11),(0,1),(4,10),(1,7),(1,2),(4,8),(3,4),
   (2,3),(3,6),(6,7),(7,8),(5,6),(5,11),(8,9),(5,9),(2,9)]

theorem tietze : ¬ ∃ f, IsPacking T f := by
  apply refute T Torder
  · decide +kernel
  · exact fun e h => List.contains_iff_mem.mp
      (List.all_eq_true.mp (show Torder.all T.contains = true by decide +kernel) e h)
  · decide +kernel
  · decide +kernel

#print axioms petersen
#print axioms tietze
end Packing.Local
