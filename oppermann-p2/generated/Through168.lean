import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through168

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-166.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-168.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps166 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/166.bin"
def caps167 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/167.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 166 => caps166.check s
  | 167 => caps167.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 166 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through168
