import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2432To2464

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2432 : State := ⟨⟨(packedColumn% "boundary-2432.bin" 0), (packedColumn% "boundary-2432.bin" 1)⟩, ⟨(packedColumn% "boundary-2432.bin" 2), (packedColumn% "boundary-2432.bin" 3)⟩, (packedColumn% "boundary-2432.bin" 4)⟩
def state2436 : State := ⟨⟨(packedColumn% "boundary-2436.bin" 0), (packedColumn% "boundary-2436.bin" 1)⟩, ⟨(packedColumn% "boundary-2436.bin" 2), (packedColumn% "boundary-2436.bin" 3)⟩, (packedColumn% "boundary-2436.bin" 4)⟩
def state2440 : State := ⟨⟨(packedColumn% "boundary-2440.bin" 0), (packedColumn% "boundary-2440.bin" 1)⟩, ⟨(packedColumn% "boundary-2440.bin" 2), (packedColumn% "boundary-2440.bin" 3)⟩, (packedColumn% "boundary-2440.bin" 4)⟩
def state2444 : State := ⟨⟨(packedColumn% "boundary-2444.bin" 0), (packedColumn% "boundary-2444.bin" 1)⟩, ⟨(packedColumn% "boundary-2444.bin" 2), (packedColumn% "boundary-2444.bin" 3)⟩, (packedColumn% "boundary-2444.bin" 4)⟩
def state2448 : State := ⟨⟨(packedColumn% "boundary-2448.bin" 0), (packedColumn% "boundary-2448.bin" 1)⟩, ⟨(packedColumn% "boundary-2448.bin" 2), (packedColumn% "boundary-2448.bin" 3)⟩, (packedColumn% "boundary-2448.bin" 4)⟩
def state2452 : State := ⟨⟨(packedColumn% "boundary-2452.bin" 0), (packedColumn% "boundary-2452.bin" 1)⟩, ⟨(packedColumn% "boundary-2452.bin" 2), (packedColumn% "boundary-2452.bin" 3)⟩, (packedColumn% "boundary-2452.bin" 4)⟩
def state2456 : State := ⟨⟨(packedColumn% "boundary-2456.bin" 0), (packedColumn% "boundary-2456.bin" 1)⟩, ⟨(packedColumn% "boundary-2456.bin" 2), (packedColumn% "boundary-2456.bin" 3)⟩, (packedColumn% "boundary-2456.bin" 4)⟩
def state2460 : State := ⟨⟨(packedColumn% "boundary-2460.bin" 0), (packedColumn% "boundary-2460.bin" 1)⟩, ⟨(packedColumn% "boundary-2460.bin" 2), (packedColumn% "boundary-2460.bin" 3)⟩, (packedColumn% "boundary-2460.bin" 4)⟩
def state2464 : State := ⟨⟨(packedColumn% "boundary-2464.bin" 0), (packedColumn% "boundary-2464.bin" 1)⟩, ⟨(packedColumn% "boundary-2464.bin" 2), (packedColumn% "boundary-2464.bin" 3)⟩, (packedColumn% "boundary-2464.bin" 4)⟩
def initial : State := state2432
def terminal : State := state2464

theorem segment2432To2436 :
    stoppedRun 2432 state2432 4 = some state2436 :=
  stoppedBatch%

theorem prefixTo2436 :
    stoppedRun 2432 initial 4 = some state2436 :=
  segment2432To2436

theorem segment2436To2440 :
    stoppedRun 2436 state2436 4 = some state2440 :=
  stoppedBatch%

theorem prefixTo2440 :
    stoppedRun 2432 initial 8 = some state2440 :=
  stoppedRun_join (start:=2432) (m:=4) (n:=4)
    prefixTo2436 segment2436To2440

theorem segment2440To2444 :
    stoppedRun 2440 state2440 4 = some state2444 :=
  stoppedBatch%

theorem prefixTo2444 :
    stoppedRun 2432 initial 12 = some state2444 :=
  stoppedRun_join (start:=2432) (m:=8) (n:=4)
    prefixTo2440 segment2440To2444

theorem segment2444To2448 :
    stoppedRun 2444 state2444 4 = some state2448 :=
  stoppedBatch%

theorem prefixTo2448 :
    stoppedRun 2432 initial 16 = some state2448 :=
  stoppedRun_join (start:=2432) (m:=12) (n:=4)
    prefixTo2444 segment2444To2448

theorem segment2448To2452 :
    stoppedRun 2448 state2448 4 = some state2452 :=
  stoppedBatch%

theorem prefixTo2452 :
    stoppedRun 2432 initial 20 = some state2452 :=
  stoppedRun_join (start:=2432) (m:=16) (n:=4)
    prefixTo2448 segment2448To2452

theorem segment2452To2456 :
    stoppedRun 2452 state2452 4 = some state2456 :=
  stoppedBatch%

theorem prefixTo2456 :
    stoppedRun 2432 initial 24 = some state2456 :=
  stoppedRun_join (start:=2432) (m:=20) (n:=4)
    prefixTo2452 segment2452To2456

theorem segment2456To2460 :
    stoppedRun 2456 state2456 4 = some state2460 :=
  stoppedBatch%

theorem prefixTo2460 :
    stoppedRun 2432 initial 28 = some state2460 :=
  stoppedRun_join (start:=2432) (m:=24) (n:=4)
    prefixTo2456 segment2456To2460

theorem segment2460To2464 :
    stoppedRun 2460 state2460 4 = some state2464 :=
  stoppedBatch%

theorem prefixTo2464 :
    stoppedRun 2432 initial 32 = some state2464 :=
  stoppedRun_join (start:=2432) (m:=28) (n:=4)
    prefixTo2460 segment2460To2464

theorem checked : stoppedRun 2432 initial 32 = some terminal :=
  prefixTo2464

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2432To2464
