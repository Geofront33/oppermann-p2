import OppermannP2.HalfTerminalFiveLimitsRead
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through48

def initial : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-44.bin"
def ending : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-48.bin"
def hardOrigin : PackedState := fiveCheckpoint% "generated-inputs/oppermann-five-observed-80-light/checkpoint-0.bin"
def caps44 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/44.bin"
def caps45 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/45.bin"
def caps46 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/46.bin"
def caps47 : Limits := fiveLimits% "generated-inputs/oppermann-five-candidate.6dHG9Z/limits-all/47.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 44 => caps44.check s
  | 45 => caps45.check s
  | 46 => caps46.check s
  | 47 => caps47.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 44 4 initial) against ending
#print axioms replay

end FivePackedReplay.Through48
