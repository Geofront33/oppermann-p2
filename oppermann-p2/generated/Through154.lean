import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through154

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-152.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-154.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps152 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/152.bin"
def caps153 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/153.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 152 => caps152.check s
  | 153 => caps153.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 152 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through154
