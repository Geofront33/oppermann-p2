import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through142

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-140.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-142.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps140 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/140.bin"
def caps141 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/141.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 140 => caps140.check s
  | 141 => caps141.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 140 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through142
