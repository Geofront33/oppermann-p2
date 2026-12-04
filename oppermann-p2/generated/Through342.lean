import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through342

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-340.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-342.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps340 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/340.bin"
def caps341 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/341.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 340 => caps340.check s
  | 341 => caps341.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 340 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through342
