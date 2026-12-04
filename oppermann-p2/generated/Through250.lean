import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through250

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-248.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-250.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps248 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/248.bin"
def caps249 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/249.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 248 => caps248.check s
  | 249 => caps249.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 248 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through250
