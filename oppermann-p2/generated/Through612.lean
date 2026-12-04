import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through612

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-610.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-612.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps610 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/610.bin"
def caps611 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/611.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 610 => caps610.check s
  | 611 => caps611.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 610 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through612
