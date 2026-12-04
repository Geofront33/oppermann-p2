import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through568

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-566.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-568.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps566 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/566.bin"
def caps567 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/567.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 566 => caps566.check s
  | 567 => caps567.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 566 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through568
