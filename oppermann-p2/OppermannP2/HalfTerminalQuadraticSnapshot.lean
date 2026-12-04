import OppermannP2.HalfTerminalQuadraticTransition

/-! Materialize the terminal checkpoint so each stage reads the preceding stage once. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.FiniteSieve

set_option maxRecDepth 60000

structure TerminalSnapshot where
  hard : Array ℤ × Array ℤ
  marks : Array (Array ℤ × Array ℤ)

private def storeSigns (last : ℕ) (bind : Bool→ℕ→ℤ) : Array ℤ × Array ℤ :=
  (Array.ofFn (fun i : Fin (last+1) => bind true i),
   Array.ofFn (fun i : Fin (last+1) => bind false i))

private def readSigns (words : Array ℤ × Array ℤ) (up : Bool) (s : ℕ) : ℤ :=
  (if up then words.1 else words.2)[s]?.getD 0

private theorem readSigns_storeSigns {last : ℕ} (bind : Bool→ℕ→ℤ) (up : Bool) {s : ℕ} (fits : s ≤ last) :
    readSigns (storeSigns last bind) up s = bind up s := by
  have live : s < last+1 := Nat.lt_succ_of_le fits
  cases up <;> simp [readSigns,storeSigns,live]

private def storeHard (last : ℕ) (hard : Table) : Array ℤ × Array ℤ := storeSigns last hard.atSign

private def readHard (hard : Array ℤ × Array ℤ) : Table :=
  ⟨readSigns hard true,readSigns hard false⟩

private theorem readHard_at {last : ℕ} (hard : Table) {s : ℕ} (fits : s ≤ last) :
    (readHard (storeHard last hard)).pos s=hard.pos s ∧
    (readHard (storeHard last hard)).neg s=hard.neg s :=
  ⟨readSigns_storeSigns hard.atSign true fits,readSigns_storeSigns hard.atSign false fits⟩

private def storeMarks (marks : ℕ→ℕ→Bool→ℤ) : Array (Array ℤ × Array ℤ) :=
  Array.ofFn (fun j : Fin 4 => storeSigns terminalHigh (fun up s => marks j s up))

private def readMarks (marks : Array (Array ℤ × Array ℤ)) (m s : ℕ) (up : Bool) : ℤ :=
  readSigns (marks[m]?.getD (#[],#[])) up s

private theorem readMarks_storeMarks (marks : ℕ→ℕ→Bool→ℤ) {m s : ℕ}
    (channel : m<4) (address : s≤terminalHigh) (up : Bool) :
    readMarks (storeMarks marks) m s up = marks m s up := by
  simpa [readMarks,storeMarks,Array.getElem?_eq_getElem,channel] using
    readSigns_storeSigns (fun u t => marks m t u) up address

def TerminalSnapshot.read (state : TerminalSnapshot) : TerminalWords :=
  ⟨readHard state.hard,readMarks state.marks⟩

def TerminalSnapshot.seed (base : Table) : TerminalSnapshot :=
  ⟨storeHard terminalHigh base,storeMarks (TerminalWords.seed base).marks⟩

theorem TerminalSnapshot.seed_sound {Q n A lower : ℕ} {base : Finset ℕ} (w : ℕ→ℝ) (hard : Table)
    (initial : ∀ {d s}, TerminalCell lower base d s →
      HalfJoint.hardMass Q n A d base ≤ hard.pos s ∧ -HalfJoint.hardMass Q n A d base ≤ hard.neg s) :
    (TerminalSnapshot.seed hard).read.Sound Q n A lower 0 true base ∅ w := by
  have valid := TerminalWords.seed_sound w hard initial
  constructor
  · intro d s cell
    obtain ⟨positive,negative⟩ := readHard_at hard cell.live
    simpa only [TerminalSnapshot.seed,TerminalSnapshot.read,TerminalWords.seed,positive,negative] using
      valid.hard cell
  · intro d s m cell channel live up
    change _ ≤ (readMarks (storeMarks (TerminalWords.seed hard).marks) m s up:ℝ)
    rw [readMarks_storeMarks _ channel cell.live]
    exact valid.marked cell channel live up

def TerminalSnapshot.advance (state : TerminalSnapshot) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) : TerminalSnapshot :=
  let hard := storeHard terminalHigh (terminalHardAfter Q M g state.read.hard)
  let view := readHard hard
  let marks := fun m s up => localMark state.read base view initial up Q level previousWeight s m M g
  ⟨hard,storeMarks (nextMark marks view)⟩

private theorem nextMark_readHard {old : TerminalWords} (base hard : Table) (initial up : Bool)
    (Q level previousWeight s m M : ℕ) (g : Group) (address : s≤terminalHigh) :
    let stored := readHard (storeHard terminalHigh hard)
    nextMark (fun i t u => localMark old base stored initial u Q level previousWeight t i M g)
      stored m s up =
    nextMark (fun i t u => localMark old base hard initial u Q level previousWeight t i M g)
      hard m s up := by
  obtain ⟨positive,negative⟩ := readHard_at hard address
  dsimp only
  induction m with
  | zero => simp only [nextMark.eq_1,localMark,fallbackAt,positive,negative]
  | succ j ih =>
    simp only [nextMark.eq_2,ih]
    simp only [localMark,neighborAt,fallbackAt,positive,negative]

theorem TerminalSnapshot.advance_hard_at (state : TerminalSnapshot) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) {s : ℕ} (address : s≤terminalHigh) :
    let stepped := (state.advance base initial Q level previousWeight M g).read
    let expected := state.read.advance base initial Q level previousWeight M g
    stepped.hard.pos s=expected.hard.pos s ∧ stepped.hard.neg s=expected.hard.neg s :=
  readHard_at _ address

theorem TerminalSnapshot.advance_mark_at (state : TerminalSnapshot) (base : Table) (initial up : Bool)
    (Q level previousWeight M : ℕ) (g : Group) {m s : ℕ} (channel : m<4) (address : s≤terminalHigh) :
    (state.advance base initial Q level previousWeight M g).read.marks m s up =
      (state.read.advance base initial Q level previousWeight M g).marks m s up := by
  let hard := terminalHardAfter Q M g state.read.hard
  let packedHard := readHard (storeHard terminalHigh hard)
  let offers := fun i t u => localMark state.read base packedHard initial u Q level previousWeight t i M g
  change readMarks (storeMarks (nextMark offers packedHard)) m s up = _
  rw [readMarks_storeMarks _ channel address]
  exact nextMark_readHard base hard initial up Q level previousWeight s m M g address

theorem TerminalSnapshot.advance_sound_of_words {Q n A lower level previousWeight M : ℕ}
    {initial : Bool} {base P : Finset ℕ} {w : ℕ→ℝ} {g : Group}
    {state : TerminalSnapshot} {baseWords : Table}
    (sound : (state.read.advance baseWords initial Q level previousWeight M g).Sound
      Q n A lower g.score false base P w) :
    (state.advance baseWords initial Q level previousWeight M g).read.Sound Q n A lower g.score false base P w := by
  constructor
  · intro d s cell
    obtain ⟨up,down⟩ := TerminalSnapshot.advance_hard_at state baseWords initial Q level previousWeight M g cell.live
    rw [up,down]
    exact sound.hard cell
  · intro d s m cell channel live up
    rw [TerminalSnapshot.advance_mark_at _ _ _ _ _ _ _ _ _ channel cell.live]
    exact sound.marked cell channel live up

#print axioms TerminalSnapshot.seed_sound
#print axioms TerminalSnapshot.advance_hard_at
#print axioms TerminalSnapshot.advance_mark_at
#print axioms TerminalSnapshot.advance_sound_of_words

end OppermannP2.HalfTerminalQuadratic
