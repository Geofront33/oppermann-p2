import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through130

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-128.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-130.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps128 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/128.bin"
def caps129 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/129.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 128 => caps128.check s
  | 129 => caps129.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 128 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through130
