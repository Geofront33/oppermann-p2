import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through398

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-396.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-398.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps396 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/396.bin"
def caps397 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/397.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 396 => caps396.check s
  | 397 => caps397.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 396 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through398
