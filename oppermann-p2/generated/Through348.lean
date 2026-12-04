import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through348

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-346.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-348.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps346 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/346.bin"
def caps347 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/347.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 346 => caps346.check s
  | 347 => caps347.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 346 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through348
