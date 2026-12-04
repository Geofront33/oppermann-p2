import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through264

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-262.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-264.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps262 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/262.bin"
def caps263 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/263.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 262 => caps262.check s
  | 263 => caps263.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 262 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through264
