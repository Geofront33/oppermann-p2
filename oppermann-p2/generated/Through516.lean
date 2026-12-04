import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through516

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-514.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-516.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps514 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/514.bin"
def caps515 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/515.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 514 => caps514.check s
  | 515 => caps515.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 514 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through516
