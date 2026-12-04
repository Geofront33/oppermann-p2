import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through512

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-510.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-512.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps510 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/510.bin"
def caps511 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/511.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 510 => caps510.check s
  | 511 => caps511.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 510 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through512
