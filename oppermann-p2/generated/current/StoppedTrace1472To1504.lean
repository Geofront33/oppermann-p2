import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1472To1504

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1472 : State := ⟨⟨(packedColumn% "boundary-1472.bin" 0), (packedColumn% "boundary-1472.bin" 1)⟩, ⟨(packedColumn% "boundary-1472.bin" 2), (packedColumn% "boundary-1472.bin" 3)⟩, (packedColumn% "boundary-1472.bin" 4)⟩
def state1476 : State := ⟨⟨(packedColumn% "boundary-1476.bin" 0), (packedColumn% "boundary-1476.bin" 1)⟩, ⟨(packedColumn% "boundary-1476.bin" 2), (packedColumn% "boundary-1476.bin" 3)⟩, (packedColumn% "boundary-1476.bin" 4)⟩
def state1480 : State := ⟨⟨(packedColumn% "boundary-1480.bin" 0), (packedColumn% "boundary-1480.bin" 1)⟩, ⟨(packedColumn% "boundary-1480.bin" 2), (packedColumn% "boundary-1480.bin" 3)⟩, (packedColumn% "boundary-1480.bin" 4)⟩
def state1484 : State := ⟨⟨(packedColumn% "boundary-1484.bin" 0), (packedColumn% "boundary-1484.bin" 1)⟩, ⟨(packedColumn% "boundary-1484.bin" 2), (packedColumn% "boundary-1484.bin" 3)⟩, (packedColumn% "boundary-1484.bin" 4)⟩
def state1488 : State := ⟨⟨(packedColumn% "boundary-1488.bin" 0), (packedColumn% "boundary-1488.bin" 1)⟩, ⟨(packedColumn% "boundary-1488.bin" 2), (packedColumn% "boundary-1488.bin" 3)⟩, (packedColumn% "boundary-1488.bin" 4)⟩
def state1492 : State := ⟨⟨(packedColumn% "boundary-1492.bin" 0), (packedColumn% "boundary-1492.bin" 1)⟩, ⟨(packedColumn% "boundary-1492.bin" 2), (packedColumn% "boundary-1492.bin" 3)⟩, (packedColumn% "boundary-1492.bin" 4)⟩
def state1496 : State := ⟨⟨(packedColumn% "boundary-1496.bin" 0), (packedColumn% "boundary-1496.bin" 1)⟩, ⟨(packedColumn% "boundary-1496.bin" 2), (packedColumn% "boundary-1496.bin" 3)⟩, (packedColumn% "boundary-1496.bin" 4)⟩
def state1500 : State := ⟨⟨(packedColumn% "boundary-1500.bin" 0), (packedColumn% "boundary-1500.bin" 1)⟩, ⟨(packedColumn% "boundary-1500.bin" 2), (packedColumn% "boundary-1500.bin" 3)⟩, (packedColumn% "boundary-1500.bin" 4)⟩
def state1504 : State := ⟨⟨(packedColumn% "boundary-1504.bin" 0), (packedColumn% "boundary-1504.bin" 1)⟩, ⟨(packedColumn% "boundary-1504.bin" 2), (packedColumn% "boundary-1504.bin" 3)⟩, (packedColumn% "boundary-1504.bin" 4)⟩
def initial : State := state1472
def terminal : State := state1504

theorem segment1472To1476 :
    stoppedRun 1472 state1472 4 = some state1476 :=
  stoppedBatch%

theorem prefixTo1476 :
    stoppedRun 1472 initial 4 = some state1476 :=
  segment1472To1476

theorem segment1476To1480 :
    stoppedRun 1476 state1476 4 = some state1480 :=
  stoppedBatch%

theorem prefixTo1480 :
    stoppedRun 1472 initial 8 = some state1480 :=
  stoppedRun_join (start:=1472) (m:=4) (n:=4)
    prefixTo1476 segment1476To1480

theorem segment1480To1484 :
    stoppedRun 1480 state1480 4 = some state1484 :=
  stoppedBatch%

theorem prefixTo1484 :
    stoppedRun 1472 initial 12 = some state1484 :=
  stoppedRun_join (start:=1472) (m:=8) (n:=4)
    prefixTo1480 segment1480To1484

theorem segment1484To1488 :
    stoppedRun 1484 state1484 4 = some state1488 :=
  stoppedBatch%

theorem prefixTo1488 :
    stoppedRun 1472 initial 16 = some state1488 :=
  stoppedRun_join (start:=1472) (m:=12) (n:=4)
    prefixTo1484 segment1484To1488

theorem segment1488To1492 :
    stoppedRun 1488 state1488 4 = some state1492 :=
  stoppedBatch%

theorem prefixTo1492 :
    stoppedRun 1472 initial 20 = some state1492 :=
  stoppedRun_join (start:=1472) (m:=16) (n:=4)
    prefixTo1488 segment1488To1492

theorem segment1492To1496 :
    stoppedRun 1492 state1492 4 = some state1496 :=
  stoppedBatch%

theorem prefixTo1496 :
    stoppedRun 1472 initial 24 = some state1496 :=
  stoppedRun_join (start:=1472) (m:=20) (n:=4)
    prefixTo1492 segment1492To1496

theorem segment1496To1500 :
    stoppedRun 1496 state1496 4 = some state1500 :=
  stoppedBatch%

theorem prefixTo1500 :
    stoppedRun 1472 initial 28 = some state1500 :=
  stoppedRun_join (start:=1472) (m:=24) (n:=4)
    prefixTo1496 segment1496To1500

theorem segment1500To1504 :
    stoppedRun 1500 state1500 4 = some state1504 :=
  stoppedBatch%

theorem prefixTo1504 :
    stoppedRun 1472 initial 32 = some state1504 :=
  stoppedRun_join (start:=1472) (m:=28) (n:=4)
    prefixTo1500 segment1500To1504

theorem checked : stoppedRun 1472 initial 32 = some terminal :=
  prefixTo1504

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1472To1504
