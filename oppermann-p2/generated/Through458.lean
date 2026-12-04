import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through458

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-456.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-458.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps456 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/456.bin"
def caps457 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/457.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 456 => caps456.check s
  | 457 => caps457.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 456 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through458
