import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through350

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-348.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-350.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps348 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/348.bin"
def caps349 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/349.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 348 => caps348.check s
  | 349 => caps349.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 348 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through350
