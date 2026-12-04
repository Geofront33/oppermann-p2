import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through392

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-390.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-392.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps390 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/390.bin"
def caps391 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/391.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 390 => caps390.check s
  | 391 => caps391.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 390 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through392
