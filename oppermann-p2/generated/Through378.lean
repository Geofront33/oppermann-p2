import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through378

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-376.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-378.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps376 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/376.bin"
def caps377 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/377.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 376 => caps376.check s
  | 377 => caps377.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 376 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through378
