import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through184

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-182.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-184.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps182 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/182.bin"
def caps183 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/183.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 182 => caps182.check s
  | 183 => caps183.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 182 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through184
