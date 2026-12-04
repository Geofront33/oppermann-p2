import OppermannP2.Analytic.D9TerminalSpatialInputBlocks

/-! Exact inputs for terminal height 2216. -/

namespace OppermannP2.D9Terminal.H2216

open Finset
open D9TerminalFirst (RectangleChoice)

set_option Elab.async false
set_option maxRecDepth 16000

def anchor : Anchor := ⟨2216,895,4384⟩

theorem bits_eq : anchor.bits = Ico 223 1075 := rfl

private def levelsData : Array ℕ := terminalSpatialLevels% 2216 852
private def choicesData : Array (Array (Array ℕ)) := terminalSpatialChoiceBlocks% 2216 852

def level (i : ℕ) : ℕ := levelsData[i-223]?.getD 0

def choice (i : ℕ) : RectangleChoice :=
  let k := i-223
  let block := choicesData[k/64]?.getD #[]
  let row := block[k%64]?.getD #[]
  let read (j : ℕ) := row[j]?.getD 0
  ⟨decide (read 0%2=1),decide (2 ≤ read 0),read 1,
    ⟨read 2,read 3,read 4,read 5⟩,read 6⟩

def anchorWord (i : ℕ) : ℕ := spatialWord anchor (choice i) i

end OppermannP2.D9Terminal.H2216
