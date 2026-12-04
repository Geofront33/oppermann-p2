import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through232

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-230.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-232.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps230 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/230.bin"
def caps231 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/231.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 230 => caps230.check s
  | 231 => caps231.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 230 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through232
