import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through104

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-102.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-104.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps102 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/102.bin"
def caps103 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/103.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 102 => caps102.check s
  | 103 => caps103.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 102 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through104
