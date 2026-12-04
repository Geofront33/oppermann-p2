import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through422

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-420.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-422.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps420 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/420.bin"
def caps421 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/421.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 420 => caps420.check s
  | 421 => caps421.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 420 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through422
