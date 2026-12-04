import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through526

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-524.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-526.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps524 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/524.bin"
def caps525 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/525.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 524 => caps524.check s
  | 525 => caps525.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 524 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through526
