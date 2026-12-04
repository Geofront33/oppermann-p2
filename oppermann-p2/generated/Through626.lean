import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through626

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-624.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-626.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps624 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/624.bin"
def caps625 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/625.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 624 => caps624.check s
  | 625 => caps625.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 624 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through626
