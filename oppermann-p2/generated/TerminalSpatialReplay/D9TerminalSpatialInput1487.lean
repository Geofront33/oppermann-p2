import OppermannP2.Analytic.D9TerminalSpatialInputBlocks

/-! Exact inputs for terminal height 1487. -/

namespace OppermannP2.D9Terminal.H1487

open Finset
open D9TerminalFirst (RectangleChoice)

set_option Elab.async false
set_option maxRecDepth 16000

def anchor : Anchor := ⟨1487,595,2916⟩

theorem bits_eq : anchor.bits = Ico 148 708 := rfl

private def levelsData : Array ℕ := terminalSpatialLevels% 1487 560
private def choicesData : Array (Array (Array ℕ)) := terminalSpatialChoiceBlocks% 1487 560

def level (i : ℕ) : ℕ := levelsData[i-148]?.getD 0

def choice (i : ℕ) : RectangleChoice :=
  let k := i-148
  let block := choicesData[k/64]?.getD #[]
  let row := block[k%64]?.getD #[]
  let read (j : ℕ) := row[j]?.getD 0
  ⟨decide (read 0%2=1),decide (2 ≤ read 0),read 1,
    ⟨read 2,read 3,read 4,read 5⟩,read 6⟩

def anchorWord (i : ℕ) : ℕ := spatialWord anchor (choice i) i

end OppermannP2.D9Terminal.H1487
