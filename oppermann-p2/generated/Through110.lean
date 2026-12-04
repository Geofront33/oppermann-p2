import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through110

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-108.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-110.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps108 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/108.bin"
def caps109 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/109.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 108 => caps108.check s
  | 109 => caps109.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 108 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through110
