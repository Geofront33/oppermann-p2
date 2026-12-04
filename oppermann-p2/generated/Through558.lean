import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through558

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-556.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-558.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps556 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/556.bin"
def caps557 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/557.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 556 => caps556.check s
  | 557 => caps557.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 556 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through558
