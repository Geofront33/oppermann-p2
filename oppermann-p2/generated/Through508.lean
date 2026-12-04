import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through508

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-506.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-508.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps506 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/506.bin"
def caps507 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/507.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 506 => caps506.check s
  | 507 => caps507.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 506 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through508
