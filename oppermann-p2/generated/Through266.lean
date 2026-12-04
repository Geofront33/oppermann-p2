import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through266

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-264.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-266.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps264 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/264.bin"
def caps265 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/265.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 264 => caps264.check s
  | 265 => caps265.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 264 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through266
