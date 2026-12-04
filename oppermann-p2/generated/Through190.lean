import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through190

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-188.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-190.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps188 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/188.bin"
def caps189 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/189.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 188 => caps188.check s
  | 189 => caps189.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 188 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through190
