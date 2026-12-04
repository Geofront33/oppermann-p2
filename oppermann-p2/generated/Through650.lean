import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through650

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-648.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-650.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps648 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/648.bin"
def caps649 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/649.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 648 => caps648.check s
  | 649 => caps649.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 648 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through650
