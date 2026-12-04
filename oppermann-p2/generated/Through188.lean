import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through188

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-186.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-188.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps186 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/186.bin"
def caps187 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/187.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 186 => caps186.check s
  | 187 => caps187.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 186 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through188
