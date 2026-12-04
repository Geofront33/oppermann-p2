import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through230

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-228.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-230.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps228 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/228.bin"
def caps229 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/229.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 228 => caps228.check s
  | 229 => caps229.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 228 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through230
