import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through364

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-362.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-364.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps362 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/362.bin"
def caps363 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/363.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 362 => caps362.check s
  | 363 => caps363.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 362 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through364
