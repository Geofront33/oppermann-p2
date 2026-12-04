import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through204

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-202.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-204.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps202 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/202.bin"
def caps203 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/203.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 202 => caps202.check s
  | 203 => caps203.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 202 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through204
