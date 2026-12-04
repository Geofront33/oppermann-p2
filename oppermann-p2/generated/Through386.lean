import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through386

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-384.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-386.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps384 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/384.bin"
def caps385 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/385.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 384 => caps384.check s
  | 385 => caps385.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 384 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through386
