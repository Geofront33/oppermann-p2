import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through488

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-486.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-488.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps486 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/486.bin"
def caps487 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/487.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 486 => caps486.check s
  | 487 => caps487.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 486 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through488
