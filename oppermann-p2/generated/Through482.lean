import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through482

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-480.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-482.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps480 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/480.bin"
def caps481 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/481.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 480 => caps480.check s
  | 481 => caps481.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 480 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through482
