import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through368

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-366.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-368.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps366 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/366.bin"
def caps367 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/367.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 366 => caps366.check s
  | 367 => caps367.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 366 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through368
