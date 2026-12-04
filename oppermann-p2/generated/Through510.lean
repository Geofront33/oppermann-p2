import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through510

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-508.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-510.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps508 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/508.bin"
def caps509 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/509.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 508 => caps508.check s
  | 509 => caps509.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 508 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through510
