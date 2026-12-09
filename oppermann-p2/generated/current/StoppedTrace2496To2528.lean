import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2496To2528

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2496 : State := ⟨⟨(packedColumn% "boundary-2496.bin" 0), (packedColumn% "boundary-2496.bin" 1)⟩, ⟨(packedColumn% "boundary-2496.bin" 2), (packedColumn% "boundary-2496.bin" 3)⟩, (packedColumn% "boundary-2496.bin" 4)⟩
def state2500 : State := ⟨⟨(packedColumn% "boundary-2500.bin" 0), (packedColumn% "boundary-2500.bin" 1)⟩, ⟨(packedColumn% "boundary-2500.bin" 2), (packedColumn% "boundary-2500.bin" 3)⟩, (packedColumn% "boundary-2500.bin" 4)⟩
def state2504 : State := ⟨⟨(packedColumn% "boundary-2504.bin" 0), (packedColumn% "boundary-2504.bin" 1)⟩, ⟨(packedColumn% "boundary-2504.bin" 2), (packedColumn% "boundary-2504.bin" 3)⟩, (packedColumn% "boundary-2504.bin" 4)⟩
def state2508 : State := ⟨⟨(packedColumn% "boundary-2508.bin" 0), (packedColumn% "boundary-2508.bin" 1)⟩, ⟨(packedColumn% "boundary-2508.bin" 2), (packedColumn% "boundary-2508.bin" 3)⟩, (packedColumn% "boundary-2508.bin" 4)⟩
def state2512 : State := ⟨⟨(packedColumn% "boundary-2512.bin" 0), (packedColumn% "boundary-2512.bin" 1)⟩, ⟨(packedColumn% "boundary-2512.bin" 2), (packedColumn% "boundary-2512.bin" 3)⟩, (packedColumn% "boundary-2512.bin" 4)⟩
def state2516 : State := ⟨⟨(packedColumn% "boundary-2516.bin" 0), (packedColumn% "boundary-2516.bin" 1)⟩, ⟨(packedColumn% "boundary-2516.bin" 2), (packedColumn% "boundary-2516.bin" 3)⟩, (packedColumn% "boundary-2516.bin" 4)⟩
def state2520 : State := ⟨⟨(packedColumn% "boundary-2520.bin" 0), (packedColumn% "boundary-2520.bin" 1)⟩, ⟨(packedColumn% "boundary-2520.bin" 2), (packedColumn% "boundary-2520.bin" 3)⟩, (packedColumn% "boundary-2520.bin" 4)⟩
def state2524 : State := ⟨⟨(packedColumn% "boundary-2524.bin" 0), (packedColumn% "boundary-2524.bin" 1)⟩, ⟨(packedColumn% "boundary-2524.bin" 2), (packedColumn% "boundary-2524.bin" 3)⟩, (packedColumn% "boundary-2524.bin" 4)⟩
def state2528 : State := ⟨⟨(packedColumn% "boundary-2528.bin" 0), (packedColumn% "boundary-2528.bin" 1)⟩, ⟨(packedColumn% "boundary-2528.bin" 2), (packedColumn% "boundary-2528.bin" 3)⟩, (packedColumn% "boundary-2528.bin" 4)⟩
def initial : State := state2496
def terminal : State := state2528

theorem segment2496To2500 :
    stoppedRun 2496 state2496 4 = some state2500 :=
  stoppedBatch%

theorem prefixTo2500 :
    stoppedRun 2496 initial 4 = some state2500 :=
  segment2496To2500

theorem segment2500To2504 :
    stoppedRun 2500 state2500 4 = some state2504 :=
  stoppedBatch%

theorem prefixTo2504 :
    stoppedRun 2496 initial 8 = some state2504 :=
  stoppedRun_join (start:=2496) (m:=4) (n:=4)
    prefixTo2500 segment2500To2504

theorem segment2504To2508 :
    stoppedRun 2504 state2504 4 = some state2508 :=
  stoppedBatch%

theorem prefixTo2508 :
    stoppedRun 2496 initial 12 = some state2508 :=
  stoppedRun_join (start:=2496) (m:=8) (n:=4)
    prefixTo2504 segment2504To2508

theorem segment2508To2512 :
    stoppedRun 2508 state2508 4 = some state2512 :=
  stoppedBatch%

theorem prefixTo2512 :
    stoppedRun 2496 initial 16 = some state2512 :=
  stoppedRun_join (start:=2496) (m:=12) (n:=4)
    prefixTo2508 segment2508To2512

theorem segment2512To2516 :
    stoppedRun 2512 state2512 4 = some state2516 :=
  stoppedBatch%

theorem prefixTo2516 :
    stoppedRun 2496 initial 20 = some state2516 :=
  stoppedRun_join (start:=2496) (m:=16) (n:=4)
    prefixTo2512 segment2512To2516

theorem segment2516To2520 :
    stoppedRun 2516 state2516 4 = some state2520 :=
  stoppedBatch%

theorem prefixTo2520 :
    stoppedRun 2496 initial 24 = some state2520 :=
  stoppedRun_join (start:=2496) (m:=20) (n:=4)
    prefixTo2516 segment2516To2520

theorem segment2520To2524 :
    stoppedRun 2520 state2520 4 = some state2524 :=
  stoppedBatch%

theorem prefixTo2524 :
    stoppedRun 2496 initial 28 = some state2524 :=
  stoppedRun_join (start:=2496) (m:=24) (n:=4)
    prefixTo2520 segment2520To2524

theorem segment2524To2528 :
    stoppedRun 2524 state2524 4 = some state2528 :=
  stoppedBatch%

theorem prefixTo2528 :
    stoppedRun 2496 initial 32 = some state2528 :=
  stoppedRun_join (start:=2496) (m:=28) (n:=4)
    prefixTo2524 segment2524To2528

theorem checked : stoppedRun 2496 initial 32 = some terminal :=
  prefixTo2528

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2496To2528
