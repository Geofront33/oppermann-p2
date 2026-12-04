import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through214

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-212.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-214.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps212 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/212.bin"
def caps213 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/213.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 212 => caps212.check s
  | 213 => caps213.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 212 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through214
