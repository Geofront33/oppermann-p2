import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through396

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-394.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-396.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps394 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/394.bin"
def caps395 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/395.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 394 => caps394.check s
  | 395 => caps395.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 394 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through396
