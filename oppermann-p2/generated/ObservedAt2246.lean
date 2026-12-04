import OppermannP2.HalfTerminalFiveReplayCheck
import OppermannP2.HalfTerminalFiveLimitsRead

open OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FivePackedReplay.ObservedAt2246

private def proposed : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-seam-last-standalone/checkpoint-2246.bin"
def caps : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2246.bin"

theorem checked : caps.check proposed = true := by decide +kernel

#print axioms checked

end FivePackedReplay.ObservedAt2246
