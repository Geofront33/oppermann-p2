import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through272

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-270.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-272.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps270 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/270.bin"
def caps271 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/271.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 270 => caps270.check s
  | 271 => caps271.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 270 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through272
