import OppermannP2.Analytic.D9TerminalSpatialInputBlocks

/-! Exact inputs for terminal height 1746. -/

namespace OppermannP2.D9Terminal.H1746

open Finset
open D9TerminalFirst (RectangleChoice)

set_option Elab.async false
set_option maxRecDepth 16000

def anchor : Anchor := ⟨1746,705,3460⟩

theorem bits_eq : anchor.bits = Ico 176 844 := rfl

private def levelsData : Array ℕ := terminalSpatialLevels% 1746 668
private def choicesData : Array (Array (Array ℕ)) := terminalSpatialChoiceBlocks% 1746 668

def level (i : ℕ) : ℕ := levelsData[i-176]?.getD 0

def choice (i : ℕ) : RectangleChoice :=
  let k := i-176
  let block := choicesData[k/64]?.getD #[]
  let row := block[k%64]?.getD #[]
  let read (j : ℕ) := row[j]?.getD 0
  ⟨decide (read 0%2=1),decide (2 ≤ read 0),read 1,
    ⟨read 2,read 3,read 4,read 5⟩,read 6⟩

def anchorWord (i : ℕ) : ℕ := spatialWord anchor (choice i) i

end OppermannP2.D9Terminal.H1746
