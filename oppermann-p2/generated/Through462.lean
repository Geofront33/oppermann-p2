import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through462

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-460.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-462.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps460 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/460.bin"
def caps461 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/461.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 460 => caps460.check s
  | 461 => caps461.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 460 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through462
