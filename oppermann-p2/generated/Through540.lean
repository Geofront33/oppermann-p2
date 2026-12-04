import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through540

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-538.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-540.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps538 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/538.bin"
def caps539 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/539.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 538 => caps538.check s
  | 539 => caps539.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 538 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through540
