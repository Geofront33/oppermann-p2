import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2464To2496

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2464 : State := ⟨⟨(packedColumn% "boundary-2464.bin" 0), (packedColumn% "boundary-2464.bin" 1)⟩, ⟨(packedColumn% "boundary-2464.bin" 2), (packedColumn% "boundary-2464.bin" 3)⟩, (packedColumn% "boundary-2464.bin" 4)⟩
def state2468 : State := ⟨⟨(packedColumn% "boundary-2468.bin" 0), (packedColumn% "boundary-2468.bin" 1)⟩, ⟨(packedColumn% "boundary-2468.bin" 2), (packedColumn% "boundary-2468.bin" 3)⟩, (packedColumn% "boundary-2468.bin" 4)⟩
def state2472 : State := ⟨⟨(packedColumn% "boundary-2472.bin" 0), (packedColumn% "boundary-2472.bin" 1)⟩, ⟨(packedColumn% "boundary-2472.bin" 2), (packedColumn% "boundary-2472.bin" 3)⟩, (packedColumn% "boundary-2472.bin" 4)⟩
def state2476 : State := ⟨⟨(packedColumn% "boundary-2476.bin" 0), (packedColumn% "boundary-2476.bin" 1)⟩, ⟨(packedColumn% "boundary-2476.bin" 2), (packedColumn% "boundary-2476.bin" 3)⟩, (packedColumn% "boundary-2476.bin" 4)⟩
def state2480 : State := ⟨⟨(packedColumn% "boundary-2480.bin" 0), (packedColumn% "boundary-2480.bin" 1)⟩, ⟨(packedColumn% "boundary-2480.bin" 2), (packedColumn% "boundary-2480.bin" 3)⟩, (packedColumn% "boundary-2480.bin" 4)⟩
def state2484 : State := ⟨⟨(packedColumn% "boundary-2484.bin" 0), (packedColumn% "boundary-2484.bin" 1)⟩, ⟨(packedColumn% "boundary-2484.bin" 2), (packedColumn% "boundary-2484.bin" 3)⟩, (packedColumn% "boundary-2484.bin" 4)⟩
def state2488 : State := ⟨⟨(packedColumn% "boundary-2488.bin" 0), (packedColumn% "boundary-2488.bin" 1)⟩, ⟨(packedColumn% "boundary-2488.bin" 2), (packedColumn% "boundary-2488.bin" 3)⟩, (packedColumn% "boundary-2488.bin" 4)⟩
def state2492 : State := ⟨⟨(packedColumn% "boundary-2492.bin" 0), (packedColumn% "boundary-2492.bin" 1)⟩, ⟨(packedColumn% "boundary-2492.bin" 2), (packedColumn% "boundary-2492.bin" 3)⟩, (packedColumn% "boundary-2492.bin" 4)⟩
def state2496 : State := ⟨⟨(packedColumn% "boundary-2496.bin" 0), (packedColumn% "boundary-2496.bin" 1)⟩, ⟨(packedColumn% "boundary-2496.bin" 2), (packedColumn% "boundary-2496.bin" 3)⟩, (packedColumn% "boundary-2496.bin" 4)⟩
def initial : State := state2464
def terminal : State := state2496

theorem segment2464To2468 :
    stoppedRun 2464 state2464 4 = some state2468 :=
  stoppedBatch%

theorem prefixTo2468 :
    stoppedRun 2464 initial 4 = some state2468 :=
  segment2464To2468

theorem segment2468To2472 :
    stoppedRun 2468 state2468 4 = some state2472 :=
  stoppedBatch%

theorem prefixTo2472 :
    stoppedRun 2464 initial 8 = some state2472 :=
  stoppedRun_join (start:=2464) (m:=4) (n:=4)
    prefixTo2468 segment2468To2472

theorem segment2472To2476 :
    stoppedRun 2472 state2472 4 = some state2476 :=
  stoppedBatch%

theorem prefixTo2476 :
    stoppedRun 2464 initial 12 = some state2476 :=
  stoppedRun_join (start:=2464) (m:=8) (n:=4)
    prefixTo2472 segment2472To2476

theorem segment2476To2480 :
    stoppedRun 2476 state2476 4 = some state2480 :=
  stoppedBatch%

theorem prefixTo2480 :
    stoppedRun 2464 initial 16 = some state2480 :=
  stoppedRun_join (start:=2464) (m:=12) (n:=4)
    prefixTo2476 segment2476To2480

theorem segment2480To2484 :
    stoppedRun 2480 state2480 4 = some state2484 :=
  stoppedBatch%

theorem prefixTo2484 :
    stoppedRun 2464 initial 20 = some state2484 :=
  stoppedRun_join (start:=2464) (m:=16) (n:=4)
    prefixTo2480 segment2480To2484

theorem segment2484To2488 :
    stoppedRun 2484 state2484 4 = some state2488 :=
  stoppedBatch%

theorem prefixTo2488 :
    stoppedRun 2464 initial 24 = some state2488 :=
  stoppedRun_join (start:=2464) (m:=20) (n:=4)
    prefixTo2484 segment2484To2488

theorem segment2488To2492 :
    stoppedRun 2488 state2488 4 = some state2492 :=
  stoppedBatch%

theorem prefixTo2492 :
    stoppedRun 2464 initial 28 = some state2492 :=
  stoppedRun_join (start:=2464) (m:=24) (n:=4)
    prefixTo2488 segment2488To2492

theorem segment2492To2496 :
    stoppedRun 2492 state2492 4 = some state2496 :=
  stoppedBatch%

theorem prefixTo2496 :
    stoppedRun 2464 initial 32 = some state2496 :=
  stoppedRun_join (start:=2464) (m:=28) (n:=4)
    prefixTo2492 segment2492To2496

theorem checked : stoppedRun 2464 initial 32 = some terminal :=
  prefixTo2496

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2464To2496
