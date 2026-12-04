import OppermannP2.HalfTerminalQuadraticPilot

/-! A local evaluator for marked stages, with no materialization of unread addresses. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.FiniteSieve

def TerminalWords.advanceLocal (old : TerminalWords) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) (g : Group) : TerminalWords :=
  ⟨⟨fun s => (hardAt Q M g old.hard s).1,fun s => (hardAt Q M g old.hard s).2⟩,
    fun m s up => markAt old base initial up Q level previousWeight M g s m⟩

theorem TerminalWords.advanceLocal_sound {Q n A lower level previousWeight M : ℕ}
    {initial : Bool} {base P : Finset ℕ} {w : ℕ → ℝ} {g : Group}
    {old : TerminalWords} {baseWords : Table}
    (known : (old.advance baseWords initial Q level previousWeight M g).Sound
      Q n A lower g.score false base P w) :
    (old.advanceLocal baseWords initial Q level previousWeight M g).Sound
      Q n A lower g.score false base P w := by
  constructor
  · intro d s cell
    have bounds := known.hard cell
    obtain ⟨positive,negative⟩ := terminalHardAfter_at Q M g old.hard cell.live
    simpa only [TerminalWords.advance,TerminalWords.advanceLocal,positive,negative] using bounds
  · intro d s m cell channel live up
    have equal := TerminalWords.advance_mark_local old baseWords initial up Q level previousWeight M g cell.live m
    simpa only [TerminalWords.advanceLocal,equal] using known.marked cell channel live up

#print axioms TerminalWords.advanceLocal_sound

end OppermannP2.HalfTerminalQuadratic
