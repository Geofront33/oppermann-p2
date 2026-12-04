import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through428

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-426.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-428.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps426 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/426.bin"
def caps427 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/427.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 426 => caps426.check s
  | 427 => caps427.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 426 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through428
