import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through198

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-196.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-198.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps196 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/196.bin"
def caps197 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/197.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 196 => caps196.check s
  | 197 => caps197.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 196 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through198
