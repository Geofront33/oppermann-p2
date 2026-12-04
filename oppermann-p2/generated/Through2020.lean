import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2018
import FiveCheckpoint2020
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2020

def initial : PackedState := FiveCheckpoint2018.packed
def ending : PackedState := FiveCheckpoint2020.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2018 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2018.bin"
def caps2019 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2019.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2018 => caps2018.check s
  | 2019 => caps2019.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2018 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2020
