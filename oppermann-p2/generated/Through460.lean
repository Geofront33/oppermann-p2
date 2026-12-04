import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through460

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-458.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-460.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps458 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/458.bin"
def caps459 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/459.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 458 => caps458.check s
  | 459 => caps459.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 458 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through460
