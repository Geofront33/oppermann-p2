import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through298

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-296.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-298.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps296 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/296.bin"
def caps297 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/297.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 296 => caps296.check s
  | 297 => caps297.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 296 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through298
