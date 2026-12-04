import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through424

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-422.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-424.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps422 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/422.bin"
def caps423 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/423.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 422 => caps422.check s
  | 423 => caps423.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 422 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through424
