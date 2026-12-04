import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through434

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-432.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-434.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps432 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/432.bin"
def caps433 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/433.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 432 => caps432.check s
  | 433 => caps433.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 432 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through434
