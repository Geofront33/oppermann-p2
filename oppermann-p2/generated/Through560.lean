import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through560

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-558.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-560.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps558 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/558.bin"
def caps559 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/559.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 558 => caps558.check s
  | 559 => caps559.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 558 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through560
