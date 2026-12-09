import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2528To2560

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2528 : State := ⟨⟨(packedColumn% "boundary-2528.bin" 0), (packedColumn% "boundary-2528.bin" 1)⟩, ⟨(packedColumn% "boundary-2528.bin" 2), (packedColumn% "boundary-2528.bin" 3)⟩, (packedColumn% "boundary-2528.bin" 4)⟩
def state2532 : State := ⟨⟨(packedColumn% "boundary-2532.bin" 0), (packedColumn% "boundary-2532.bin" 1)⟩, ⟨(packedColumn% "boundary-2532.bin" 2), (packedColumn% "boundary-2532.bin" 3)⟩, (packedColumn% "boundary-2532.bin" 4)⟩
def state2536 : State := ⟨⟨(packedColumn% "boundary-2536.bin" 0), (packedColumn% "boundary-2536.bin" 1)⟩, ⟨(packedColumn% "boundary-2536.bin" 2), (packedColumn% "boundary-2536.bin" 3)⟩, (packedColumn% "boundary-2536.bin" 4)⟩
def state2540 : State := ⟨⟨(packedColumn% "boundary-2540.bin" 0), (packedColumn% "boundary-2540.bin" 1)⟩, ⟨(packedColumn% "boundary-2540.bin" 2), (packedColumn% "boundary-2540.bin" 3)⟩, (packedColumn% "boundary-2540.bin" 4)⟩
def state2544 : State := ⟨⟨(packedColumn% "boundary-2544.bin" 0), (packedColumn% "boundary-2544.bin" 1)⟩, ⟨(packedColumn% "boundary-2544.bin" 2), (packedColumn% "boundary-2544.bin" 3)⟩, (packedColumn% "boundary-2544.bin" 4)⟩
def state2548 : State := ⟨⟨(packedColumn% "boundary-2548.bin" 0), (packedColumn% "boundary-2548.bin" 1)⟩, ⟨(packedColumn% "boundary-2548.bin" 2), (packedColumn% "boundary-2548.bin" 3)⟩, (packedColumn% "boundary-2548.bin" 4)⟩
def state2552 : State := ⟨⟨(packedColumn% "boundary-2552.bin" 0), (packedColumn% "boundary-2552.bin" 1)⟩, ⟨(packedColumn% "boundary-2552.bin" 2), (packedColumn% "boundary-2552.bin" 3)⟩, (packedColumn% "boundary-2552.bin" 4)⟩
def state2556 : State := ⟨⟨(packedColumn% "boundary-2556.bin" 0), (packedColumn% "boundary-2556.bin" 1)⟩, ⟨(packedColumn% "boundary-2556.bin" 2), (packedColumn% "boundary-2556.bin" 3)⟩, (packedColumn% "boundary-2556.bin" 4)⟩
def state2560 : State := ⟨⟨(packedColumn% "boundary-2560.bin" 0), (packedColumn% "boundary-2560.bin" 1)⟩, ⟨(packedColumn% "boundary-2560.bin" 2), (packedColumn% "boundary-2560.bin" 3)⟩, (packedColumn% "boundary-2560.bin" 4)⟩
def initial : State := state2528
def terminal : State := state2560

theorem segment2528To2532 :
    stoppedRun 2528 state2528 4 = some state2532 :=
  stoppedBatch%

theorem prefixTo2532 :
    stoppedRun 2528 initial 4 = some state2532 :=
  segment2528To2532

theorem segment2532To2536 :
    stoppedRun 2532 state2532 4 = some state2536 :=
  stoppedBatch%

theorem prefixTo2536 :
    stoppedRun 2528 initial 8 = some state2536 :=
  stoppedRun_join (start:=2528) (m:=4) (n:=4)
    prefixTo2532 segment2532To2536

theorem segment2536To2540 :
    stoppedRun 2536 state2536 4 = some state2540 :=
  stoppedBatch%

theorem prefixTo2540 :
    stoppedRun 2528 initial 12 = some state2540 :=
  stoppedRun_join (start:=2528) (m:=8) (n:=4)
    prefixTo2536 segment2536To2540

theorem segment2540To2544 :
    stoppedRun 2540 state2540 4 = some state2544 :=
  stoppedBatch%

theorem prefixTo2544 :
    stoppedRun 2528 initial 16 = some state2544 :=
  stoppedRun_join (start:=2528) (m:=12) (n:=4)
    prefixTo2540 segment2540To2544

theorem segment2544To2548 :
    stoppedRun 2544 state2544 4 = some state2548 :=
  stoppedBatch%

theorem prefixTo2548 :
    stoppedRun 2528 initial 20 = some state2548 :=
  stoppedRun_join (start:=2528) (m:=16) (n:=4)
    prefixTo2544 segment2544To2548

theorem segment2548To2552 :
    stoppedRun 2548 state2548 4 = some state2552 :=
  stoppedBatch%

theorem prefixTo2552 :
    stoppedRun 2528 initial 24 = some state2552 :=
  stoppedRun_join (start:=2528) (m:=20) (n:=4)
    prefixTo2548 segment2548To2552

theorem segment2552To2556 :
    stoppedRun 2552 state2552 4 = some state2556 :=
  stoppedBatch%

theorem prefixTo2556 :
    stoppedRun 2528 initial 28 = some state2556 :=
  stoppedRun_join (start:=2528) (m:=24) (n:=4)
    prefixTo2552 segment2552To2556

theorem segment2556To2560 :
    stoppedRun 2556 state2556 4 = some state2560 :=
  stoppedBatch%

theorem prefixTo2560 :
    stoppedRun 2528 initial 32 = some state2560 :=
  stoppedRun_join (start:=2528) (m:=28) (n:=4)
    prefixTo2556 segment2556To2560

theorem checked : stoppedRun 2528 initial 32 = some terminal :=
  prefixTo2560

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2528To2560
