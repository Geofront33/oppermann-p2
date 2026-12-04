import FiveCheckpoint2428
import OppermannP2.HalfTerminalFiveLimitsRead

open OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FivePackedReplay.ObservedAt2428

def caps : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2428.bin"
theorem checked : caps.check FiveCheckpoint2428.packed=true := by decide +kernel

#print axioms checked

end FivePackedReplay.ObservedAt2428
