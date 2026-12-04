import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through240

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-238.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-240.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps238 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/238.bin"
def caps239 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/239.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 238 => caps238.check s
  | 239 => caps239.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 238 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through240
