import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through304

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-302.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-304.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps302 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/302.bin"
def caps303 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/303.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 302 => caps302.check s
  | 303 => caps303.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 302 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through304
