import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through178

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-176.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-178.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps176 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/176.bin"
def caps177 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/177.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 176 => caps176.check s
  | 177 => caps177.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 176 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through178
