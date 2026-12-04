import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through408

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-406.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-408.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps406 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/406.bin"
def caps407 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/407.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 406 => caps406.check s
  | 407 => caps407.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 406 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through408
