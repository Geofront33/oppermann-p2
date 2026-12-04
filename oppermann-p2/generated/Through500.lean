import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through500

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-498.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-500.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps498 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/498.bin"
def caps499 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/499.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 498 => caps498.check s
  | 499 => caps499.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 498 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through500
