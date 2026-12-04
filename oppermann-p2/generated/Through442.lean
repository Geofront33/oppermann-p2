import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through442

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-440.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-442.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps440 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/440.bin"
def caps441 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/441.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 440 => caps440.check s
  | 441 => caps441.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 440 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through442
