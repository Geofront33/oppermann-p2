import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through502

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-500.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-502.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps500 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/500.bin"
def caps501 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/501.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 500 => caps500.check s
  | 501 => caps501.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 500 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through502
