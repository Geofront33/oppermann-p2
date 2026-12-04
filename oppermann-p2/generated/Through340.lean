import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through340

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-338.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-340.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps338 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/338.bin"
def caps339 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/339.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 338 => caps338.check s
  | 339 => caps339.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 338 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through340
