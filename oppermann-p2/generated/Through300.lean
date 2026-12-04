import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through300

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-298.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-300.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps298 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/298.bin"
def caps299 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/299.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 298 => caps298.check s
  | 299 => caps299.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 298 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through300
