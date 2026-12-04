import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through136

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-134.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-136.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps134 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/134.bin"
def caps135 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/135.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 134 => caps134.check s
  | 135 => caps135.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 134 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through136
