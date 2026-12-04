import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through490

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-488.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-490.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps488 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/488.bin"
def caps489 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/489.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 488 => caps488.check s
  | 489 => caps489.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 488 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through490
