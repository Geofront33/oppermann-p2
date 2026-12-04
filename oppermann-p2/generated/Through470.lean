import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through470

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-468.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-470.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps468 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/468.bin"
def caps469 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/469.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 468 => caps468.check s
  | 469 => caps469.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 468 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through470
