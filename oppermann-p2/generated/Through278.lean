import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through278

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-276.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-278.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps276 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/276.bin"
def caps277 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/277.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 276 => caps276.check s
  | 277 => caps277.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 276 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through278
