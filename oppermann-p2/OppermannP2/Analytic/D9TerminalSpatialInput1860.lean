import OppermannP2.Analytic.D9TerminalSpatialCertificate

/-! Exact inputs for terminal height 1860. -/

namespace OppermannP2.D9Terminal.H1860

open Finset
open D9TerminalFirst (RectangleChoice)

def anchor : Anchor := ⟨1860,751,3672⟩

theorem bits_eq : anchor.bits = Ico 187 897 := rfl

private def levelsData : Array ℕ := terminalSpatialLevels% 1860 710
private def choicesData : Array (Array ℕ) := terminalSpatialChoices% 1860 710

def level (i : ℕ) : ℕ := levelsData[i-187]?.getD 0

def choice (i : ℕ) : RectangleChoice :=
  let row := choicesData[i-187]?.getD #[]
  let read (j : ℕ) := row[j]?.getD 0
  ⟨decide (read 0%2=1),decide (2 ≤ read 0),read 1,
    ⟨read 2,read 3,read 4,read 5⟩,read 6⟩

def anchorWord (i : ℕ) : ℕ := spatialWord anchor (choice i) i

end OppermannP2.D9Terminal.H1860
