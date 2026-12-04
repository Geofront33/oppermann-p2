import OppermannP2.HalfTerminalFiveLimitsRead
import FiveCheckpoint0
import FiveCheckpoint2020
import FiveCheckpoint2022
import OppermannP2.HalfTerminalFiveReplayCheck

open OppermannP2.HalfTerminalFive

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace FivePackedReplay.Through2022

def initial : PackedState := FiveCheckpoint2020.packed
def ending : PackedState := FiveCheckpoint2022.packed
def hardOrigin : PackedState := FiveCheckpoint0.packed
def caps2020 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2020.bin"
def caps2021 : Limits := fiveLimits% "data/handoff-2026-12-03/five/limits/2021.bin"
noncomputable def observe : Observe := fun a s => match a with
  | 2020 => caps2020.check s
  | 2021 => caps2021.check s
  | _ => false

checkFive% replay (runPackedFrom hardOrigin.hard observe 2020 2 initial) against ending
#print axioms replay

end FivePackedReplay.Through2022
