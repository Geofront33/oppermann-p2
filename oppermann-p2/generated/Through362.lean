import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through362

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-360.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-362.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps360 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/360.bin"
def caps361 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/361.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 360 => caps360.check s
  | 361 => caps361.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 360 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through362
