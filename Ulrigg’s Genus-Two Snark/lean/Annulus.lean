import Std
/- Abstract switching game.  The implications used as topological input are
   stated in Closed. No embedded-graph theorem is assumed as an axiom. -/
namespace Annulus
abbrev C := Fin 3
abbrev Word := C × C × C × C

def colors : List C := [0,1,2]
def pairs : List Nat := [0,1,2,3]

def balanced : Word → Bool
  | (a,b,c,d) => (a == b && c == d) || (a == c && b == d) || (a == d && b == c)

def good : Word → Bool
  | (a,b,c,d) => a != c && b != d

def covers (h : C) : Word → Bool
  | (a,b,c,d) => a != h && b != h && c != h && d != h

def swap (h x : C) : C := ⟨(6 - h.val - x.val) % 3, Nat.mod_lt _ (by decide)⟩

def flip (h : C) (i : Nat) : Word → Word
  | (a,b,c,d) =>
    match i with
    | 0 => (swap h a,swap h b,c,d)
    | 1 => (a,swap h b,swap h c,d)
    | 2 => (a,b,swap h c,swap h d)
    | _ => (swap h a,b,c,swap h d)

def words : List Word :=
  colors.flatMap (fun a => colors.flatMap (fun b =>
    colors.flatMap (fun c => colors.map (fun d => (a,b,c,d)))))

theorem listed (x : Word) : x ∈ words := by
  have hc : ∀ z : C, z ∈ colors := by decide
  obtain ⟨a,b,c,d⟩ := x
  exact List.mem_flatMap.mpr ⟨a,hc a,List.mem_flatMap.mpr ⟨b,hc b,
    List.mem_flatMap.mpr ⟨c,hc c,List.mem_map.mpr ⟨d,hc d,rfl⟩⟩⟩⟩

def possible (p : Word → Word → Bool) (x y : Word) : Bool :=
  colors.all fun h => !(covers h x) ||
    pairs.any (fun i => p (flip h i x) y) ||
    (covers h y && pairs.all (fun j => pairs.any fun i => p (flip h i x) (flip h j y)))

def left : Nat → Word → Word → Bool
  | 0,x,y => balanced x && balanced y && !(good x && good y)
  | n+1,x,y => left n x y && possible (left n) x y && possible (left n) y x

/-- Swapping sides and two elementary annular path rules, on a symmetric
    relation of realizable ordered words. No sufficiency claim on the rules. -/
structure Closed (s : Word → Word → Prop) : Prop where
  rev : ∀ {x y}, s x y → s y x
  ok : ∀ {x y}, s x y → balanced x = true
  move : ∀ {x y}, s x y → ∀ h, covers h x = true →
    (∃ i ∈ pairs, s (flip h i x) y) ∨
      (covers h y = true ∧ ∀ j ∈ pairs, ∃ i ∈ pairs, s (flip h i x) (flip h j y))

theorem possible_of_closed {s : Word → Word → Prop} {p : Word → Word → Bool}
    (hs : Closed s) (keep : ∀ x y, s x y → p x y = true)
    {x y : Word} (hxy : s x y) : possible p x y = true := by
  apply List.all_eq_true.mpr
  intro h _
  by_cases c : covers h x = true
  · rcases hs.move hxy h c with ⟨i,hi,hi'⟩ | ⟨cy,hj⟩
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr
        (.inr (List.any_eq_true.mpr ⟨i,hi,keep _ _ hi'⟩))))
    · refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
        ⟨cy,List.all_eq_true.mpr ?_⟩))
      intro j hmem
      obtain ⟨i,hi,e⟩ := hj j hmem
      exact List.any_eq_true.mpr ⟨i,hi,keep _ _ e⟩
  · simp [c]

theorem nil_after_three :
    (words.all fun x => words.all fun y => !(left 3 x y)) = true := by
  set_option maxHeartbeats 24000000 in
  set_option maxRecDepth 12000 in
  decide +kernel

/-- Any nonempty balanced symmetric support satisfying these path
    implications contains a pair of simultaneously splittable words. -/
theorem repair {s : Word → Word → Prop} (hs : Closed s) (start : ∃ x y, s x y) :
    ∃ x y, s x y ∧ good x = true ∧ good y = true := by
  apply Classical.byContradiction
  intro h
  have keep : ∀ n x y, s x y → left n x y = true := by
    intro n
    induction n with
    | zero =>
      intro x y hxy
      have bad : (good x && good y) ≠ true :=
        fun hh => h ⟨x,y,hxy,Bool.and_eq_true_iff.mp hh⟩
      simp only [left,hs.ok hxy,hs.ok (hs.rev hxy),Bool.true_and]
      simp [bad]
    | succ n ih =>
      intro x y hxy
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨ih _ _ hxy,possible_of_closed hs ih hxy⟩,possible_of_closed hs ih (hs.rev hxy)⟩
  obtain ⟨x,y,hxy⟩ := start
  have impossible := List.all_eq_true.mp (List.all_eq_true.mp nil_after_three x (listed x)) y (listed y)
  simp [keep 3 x y hxy] at impossible

#print axioms repair
end Annulus
