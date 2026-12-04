import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through228

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-226.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-228.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-production/checkpoint-0.bin"
def caps226 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/226.bin"
def caps227 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/227.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 226 => caps226.check s
  | 227 => caps227.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 226 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through228
