import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through390

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-388.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-390.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps388 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/388.bin"
def caps389 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/389.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 388 => caps388.check s
  | 389 => caps389.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 388 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through390
