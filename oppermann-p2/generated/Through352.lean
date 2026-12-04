import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through352

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-350.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-352.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps350 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/350.bin"
def caps351 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/351.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 350 => caps350.check s
  | 351 => caps351.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 350 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through352
