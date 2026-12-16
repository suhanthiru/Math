import Network.Actions
import Network.TwoPort

/-! Interpretation of the computed alternatives inside the host. -/
namespace Network.Net
open Packing.Local
open Packing.Dense

def CheckedTable := (sizes.all fun p => validated p.1 p.2) = true

variable {V E : Type} {G : Net V E} {R : V → Prop}
  {n : Nat} {g : Graph} {N : Catalog V} {M : Catalog E}
  {c : List Nat} {ports : List Nat} {a : Action} {D : G.Chart R n g}

namespace Chart
theorem direct (ex : D.ExactEdges) (cov : coversPorts n g ports = true) (ok : packing g c = true)
    (bd : boundary g c ports false = true) : G.Patchable R := by
  intro f same
  obtain ⟨h,ph⟩ := D.paint f Palette.basic ok
  exact ⟨h,(ph.patch ok ((D.lists ex cov).fits same) bd).mono (packing_data ok).2.1⟩

theorem two_special_ports (h : pairPorts n g ports = true) :
    ∃ i j, ports = [i,j] ∧ 3 ≤ n ∧ i < n ∧ j < n ∧ i ≠ j ∧
      (nbrs n g i).length = 2 ∧ (nbrs n g j).length = 2 := by
  match ports with
  | [i,j] =>
    exact ⟨i,j,rfl,by simpa [pairPorts,and_assoc] using h⟩
  | [] | [_] | _::_::_::_ => simp [pairPorts] at h

def Irreducible (D : G.Chart R n g) : Prop :=
  ∀ {i j : Nat} {e d : E} {c : List Nat}, D.Gates i j e d → 3 ≤ n → packing g c = true →
    c.count 3 = 1 → boundary g c [i,j] true = true → buffer g c [i,j] = true → False

theorem effective (good : ¬G.Exceptional) (no : D.Irreducible) (ex : D.ExactEdges)
    (valid : cert n g a c = true) : G.Patchable R := by
  cases a with
  | P =>
    obtain ⟨len,ok⟩ := andTrue valid
    have sz : n = 10 := beq_iff_eq.mp len
    subst n
    exact False.elim (good (.inl ⟨(D.model ex).rename _ ok⟩))
  | T =>
    obtain ⟨len,ok⟩ := andTrue valid
    have sz : n = 12 := beq_iff_eq.mp len
    subst n
    exact False.elim (good (.inr ⟨(D.model ex).rename _ ok⟩))
  | reduce =>
    simp only [cert,Bool.and_eq_true,beq_iff_eq,and_assoc] at valid
    obtain ⟨two,pnt,one,bd,buf⟩ := valid
    have cov := covers n g
    have ok := verifies pnt
    obtain ⟨i,j,eq,sz,hi,hj,ne,li,lj⟩ := two_special_ports two
    rw [eq] at cov bd buf
    obtain ⟨e,ie,oe⟩ := D.gate hi li
    obtain ⟨d,id,od⟩ := D.gate hj lj
    have gates : D.Gates i j e d := ⟨hi,hj,ne,ie,id,oe,od,D.lists ex cov⟩
    exact False.elim (no gates sz ok one bd buf)
  | ordinary | pack =>
    obtain ⟨ok,bd⟩ := andTrue valid
    exact direct ex (covers n g) (verifies ok) bd

theorem read_word (tested : CheckedTable) {m : Nat} {w : Word} {ch : Graph}
    {D : G.Chart R (w.length+m) (base m w ++ ch)}
    (good : ¬G.Exceptional) (no : D.Irreducible) (ex : D.ExactEdges)
    (size : (w.length,m) ∈ sizes) (stuck : Extends m (w.length-1) [1] w.reverse)
    (matching : ch ∈ matchings (allowedChords m w)) : G.Patchable R := by
  have orbit := classification size stuck
  rw [List.reverse_reverse] at orbit
  obtain ⟨a,c,valid⟩ := action tested size orbit matching
  exact effective good no ex valid

theorem effective_word (tested : CheckedTable) {m : Nat} {w : Word} {ch : Graph}
    {D : G.Chart R (w.length+m) (base m w ++ ch)}
    {baseColor : Paint E} (B : G.Critical N M baseColor) (paid : G.Paid M R baseColor) (ex : D.ExactEdges)
    (size : (w.length,m) ∈ sizes) (stuck : Extends m (w.length-1) [1] w.reverse)
    (matching : ch ∈ matchings (allowedChords m w)) : G.Patchable R := by
  refine read_word tested B.good ?_ ex size stuck matching
  intro i j e d s gates sz ok one bd buf
  exact gates.impossible B paid sz ok one bd buf

#print axioms effective_word
end Chart
end Network.Net
