import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through432

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-430.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-432.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps430 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/430.bin"
def caps431 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/431.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 430 => caps430.check s
  | 431 => caps431.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 430 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through432
