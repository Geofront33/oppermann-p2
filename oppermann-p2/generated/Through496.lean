import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through496

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-494.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-496.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps494 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/494.bin"
def caps495 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/495.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 494 => caps494.check s
  | 495 => caps495.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 494 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through496
