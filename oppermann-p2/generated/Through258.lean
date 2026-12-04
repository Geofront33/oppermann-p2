import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through258

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-256.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-258.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps256 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/256.bin"
def caps257 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/257.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 256 => caps256.check s
  | 257 => caps257.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 256 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through258
