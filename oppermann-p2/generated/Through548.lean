import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through548

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-546.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-548.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps546 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/546.bin"
def caps547 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/547.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 546 => caps546.check s
  | 547 => caps547.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 546 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through548
