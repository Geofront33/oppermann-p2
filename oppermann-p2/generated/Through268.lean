import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through268

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-266.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-268.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps266 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/266.bin"
def caps267 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/267.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 266 => caps266.check s
  | 267 => caps267.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 266 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through268
