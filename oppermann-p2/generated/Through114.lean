import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through114

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-112.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-114.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps112 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/112.bin"
def caps113 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/113.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 112 => caps112.check s
  | 113 => caps113.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 112 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through114
