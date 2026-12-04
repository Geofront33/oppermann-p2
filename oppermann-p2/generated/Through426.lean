import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through426

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-424.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-426.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps424 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/424.bin"
def caps425 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/425.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 424 => caps424.check s
  | 425 => caps425.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 424 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through426
