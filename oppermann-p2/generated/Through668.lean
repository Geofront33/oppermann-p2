import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through668

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-666.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-668.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps666 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/666.bin"
def caps667 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/667.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 666 => caps666.check s
  | 667 => caps667.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 666 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through668
