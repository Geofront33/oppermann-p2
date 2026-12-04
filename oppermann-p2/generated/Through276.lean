import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through276

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-274.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-276.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps274 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/274.bin"
def caps275 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/275.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 274 => caps274.check s
  | 275 => caps275.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 274 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through276
