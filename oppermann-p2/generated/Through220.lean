import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through220

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-218.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-220.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps218 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/218.bin"
def caps219 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/219.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 218 => caps218.check s
  | 219 => caps219.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 218 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through220
