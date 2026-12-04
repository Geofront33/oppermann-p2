import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through172

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-170.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-172.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps170 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/170.bin"
def caps171 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/171.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 170 => caps170.check s
  | 171 => caps171.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 170 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through172
