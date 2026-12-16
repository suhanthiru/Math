"""Remaining generated Lean statements joining the metric and arithmetic steps."""
def finish(put,active,bits,Y,total,group,add_list):
    put('''
private theorem tail_zero {y : Image} (hy : sub y (q 0)) (i : Fin 50) (hi : 14 ≤ i.val) :
    y i = 0 := by
  have c := hy i
  have h : q 0 i = 0 :=
    (by decide : ∀ j : Fin 50, 14 ≤ j.val → q 0 j = 0) i hi
  omega

private theorem shorten {m n : Nat} (x : Word m) (u : Word n)
    (hl : n ≤ m) (h : ∀ (i : Fin m) (j : Fin n), i.val = j.val → x i = u j)
    (hz : ∀ i : Fin m, n ≤ i.val → x i = 0) : mass x = mass u := by
  induction n generalizing m with
  | zero =>
    have e : x = fun _ => 0 := funext (fun i => hz i (Nat.zero_le _))
    rw [e]
    change mass (n := m) (fun _ => 0) = 0
    clear h hz e x hl
    induction m with
    | zero => rfl
    | succ k ih => exact (Nat.zero_add _).trans ih
  | succ k ih =>
    cases m with
    | zero => omega
    | succ b =>
      exact congr (congrArg Nat.add (h 0 0 rfl))
        (ih (m := b) (fun i => x i.succ) (fun i => u i.succ)
          (by omega) (fun i j e => h i.succ j.succ (by simp [e]))
          (fun i e => hz i.succ (by simp [e])))
''')
    put('private theorem expand (y : Image) (h : ∀ i : Fin 50, 14 ≤ i.val → y i = 0) :')
    put('    mass y = '+add_list([f'y {i}' for i in range(14)]+['0'])+' := by')
    put('''  let u : Word 14 := fun i => y ⟨i.val, by omega⟩
  have he : ∀ (i : Fin 50) (j : Fin 14), i.val = j.val → y i = u j := by
    intro i j e
    exact congrArg y (Fin.ext e)
  exact (shorten y u (by decide) he h).trans (by rfl)

private theorem over (y : Image) (hy : sub y (q 0)) (t : Terminal) :''')
    put('    overlap y (q t) = '+add_list([f'min (y {i}) (q t {i})' for i in range(14)]+['0'])+' := by')
    put('''  apply expand (fun i => min (y i) (q t i))
  intro i hi
  simp [tail_zero hy i hi]
''')
    for s in active:
        put(f'private theorem cap{s} (y : Image) (hy : sub y (q 0)) : (readOut y).{s} ≤ {Y[s]} * 1 := by')
        put(f'  change {group(s)} ≤ {Y[s]}')
        for i,b in enumerate(bits):
            if s==b:put(f'  have a{i} : y {i} ≤ 1 := hy {i}')
        put('  omega\n')
        put(f'private theorem ord{s} (x z : Image) (h : sub x z) : (readOut x).{s} ≤ (readOut z).{s} := by')
        put(f'  change {group(s,"x")} ≤ {group(s,"z")}')
        for i,b in enumerate(bits):
            if s==b:put(f'  have a{i} := h {i}')
        put('  omega\n')
    put(f'private theorem readMass (y : Image) (hy : sub y (q 0)) : {total("A")} ≤ mass y := by')
    put('  rw [expand y (tail_zero hy)]')
    put('  change '+' + '.join(f'({group(s)})' for s in active)+' ≤')
    put('    '+add_list([f'y {j}' for j in range(14)]+['0']))
    put('  omega\n')
    for j,p in enumerate('ABCDEFGH'):
        put(f'private theorem read{p} (y : Image) (hy : sub y (q 0)) : overlap y (q {j}) ≤')
        put(f'    {total(p)} := by')
        put(f'  rw [over y hy {j}]')
        put('  change '+add_list([f'min (y {i}) {int(p in s)}' for i,s in enumerate(bits)]+['0'])+' ≤')
        put('    '+' + '.join(f'({group(s)})' for s in active if p in s))
        put('  simp only [Nat.min_zero, Nat.zero_add, Nat.add_zero]' if j else '  simp only [Nat.add_zero]')
        # Eliminate each minimum before omega, to avoid unnecessary case splits.
        for i,s in enumerate(bits):
            if p in s:put(f'  rw [Nat.min_eq_left (show y {i} ≤ 1 from hy {i})]')
        put('  omega\n')
    put('''section Derivation
variable (f : domain → Image) (h : IsMap f)
include h

private theorem target :
    mass (raw (terminal 0)) = mass (f (terminal 0)) := by
  rw [h.atPins]
  exact balanced 0

private theorem orig : f (terminal 8) = (fun _ => 0) := by
  rw [h.atPins]
  exact funext atZero

private theorem atSupport (x : Point) (hx : x ∈ words) :
    sub (f (atWord x hx)) (q 0) := by
  rw [← h.atPins 0]
  exact Interval.support raw f h.lipschitz (terminal 8) (terminal 0)
    (funext atOrigin) (orig f h) (target f h) (atWord x hx) (insideAll x hx)

private theorem atRank (x : Point) (hx : x ∈ words) :
    mass (f (atWord x hx)) = x.d + x.i + x.j + x.k := by
  have r := Interval.rank raw f h.lipschitz (terminal 8) (terminal 0)
    (funext atOrigin) (orig f h) (target f h) (atWord x hx) (insideAll x hx)
  exact r.trans (countAll x hx)

private theorem atOrder (x z : Point) (hx : x ∈ words) (hz : z ∈ words) (b : below x z) :
    sub (f (atWord x hx)) (f (atWord z hz)) :=
  Interval.monotone raw f h.lipschitz (terminal 8) (terminal 0) (funext atOrigin)
    (orig f h) (target f h) (atWord x hx) (atWord z hz) (insideAll x hx) (insideAll z hz) (nested b)

private theorem atCoverage (x : Point) (hx : x ∈ words) (t : Terminal) :
    overlap (emit x) (p t) ≤ overlap (f (atWord x hx)) (q t) := by
  rw [← h.atPins t]
  have bal : mass (raw (terminal t)) = mass (f (terminal t)) := by
    rw [h.atPins]
    exact balanced t
  exact Interval.cover raw f h.lipschitz (terminal 8) (terminal 0)
    (funext atOrigin) (orig f h) (target f h) (atWord x hx) (terminal t) (insideAll x hx) bal

omit h in
private def counts (x : Point) : Output :=
  if hx : x ∈ words then readOut (f (atWord x hx))
  else readOut (q 8)

omit h in
private theorem atCounts (x : Point) (hx : x ∈ words) :
    counts f x = readOut (f (atWord x hx)) := by
  simp [counts, hx]

private theorem deriveRules : Rules 1 (counts f) where''')
    for s in active:
        put(f'  cap{s} x hx := by')
        put(f'    rw [atCounts f x hx]')
        put(f'    exact cap{s} _ (atSupport f h x hx)')
    put('''  mass x hx := by
    rw [atCounts f x hx, Nat.mul_one, ← atRank f h x hx]
    exact readMass _ (atSupport f h x hx)''')
    for j,p in enumerate('ABCDEFGH'):
        put(f'  cover{p} x hx := by')
        put(f'    rw [atCounts f x hx, Nat.mul_one, ← need{p} x hx]')
        put(f'    exact Nat.le_trans (atCoverage f h x hx {j}) (read{p} _ (atSupport f h x hx))')
    for s in active:
        put(f'  order{s} x z hx hz b := by')
        put('    rw [atCounts f x hx, atCounts f z hz]')
        put(f'    exact ord{s} _ _ (atOrder f h x z hx hz b)')
    put('''
theorem noMap : False := StarBounds.impossible _ (deriveRules f h)
end Derivation

theorem noIntegerContraction : ¬ ∃ f : domain → Image, IsMap f := by
  rintro ⟨f,h⟩
  exact noMap f h

#print axioms noIntegerContraction''')
