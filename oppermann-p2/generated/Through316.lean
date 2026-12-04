import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through316

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-314.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-316.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps314 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/314.bin"
def caps315 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/315.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 314 => caps314.check s
  | 315 => caps315.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 314 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through316
