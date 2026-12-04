import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through420

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-418.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-420.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps418 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/418.bin"
def caps419 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/419.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 418 => caps418.check s
  | 419 => caps419.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 418 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through420
