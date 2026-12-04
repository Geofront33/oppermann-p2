import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through370

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-368.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-370.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps368 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/368.bin"
def caps369 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/369.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 368 => caps368.check s
  | 369 => caps369.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 368 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through370
