import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1408To1440

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1408 : State := ⟨⟨(packedColumn% "boundary-1408.bin" 0), (packedColumn% "boundary-1408.bin" 1)⟩, ⟨(packedColumn% "boundary-1408.bin" 2), (packedColumn% "boundary-1408.bin" 3)⟩, (packedColumn% "boundary-1408.bin" 4)⟩
def state1412 : State := ⟨⟨(packedColumn% "boundary-1412.bin" 0), (packedColumn% "boundary-1412.bin" 1)⟩, ⟨(packedColumn% "boundary-1412.bin" 2), (packedColumn% "boundary-1412.bin" 3)⟩, (packedColumn% "boundary-1412.bin" 4)⟩
def state1416 : State := ⟨⟨(packedColumn% "boundary-1416.bin" 0), (packedColumn% "boundary-1416.bin" 1)⟩, ⟨(packedColumn% "boundary-1416.bin" 2), (packedColumn% "boundary-1416.bin" 3)⟩, (packedColumn% "boundary-1416.bin" 4)⟩
def state1420 : State := ⟨⟨(packedColumn% "boundary-1420.bin" 0), (packedColumn% "boundary-1420.bin" 1)⟩, ⟨(packedColumn% "boundary-1420.bin" 2), (packedColumn% "boundary-1420.bin" 3)⟩, (packedColumn% "boundary-1420.bin" 4)⟩
def state1424 : State := ⟨⟨(packedColumn% "boundary-1424.bin" 0), (packedColumn% "boundary-1424.bin" 1)⟩, ⟨(packedColumn% "boundary-1424.bin" 2), (packedColumn% "boundary-1424.bin" 3)⟩, (packedColumn% "boundary-1424.bin" 4)⟩
def state1428 : State := ⟨⟨(packedColumn% "boundary-1428.bin" 0), (packedColumn% "boundary-1428.bin" 1)⟩, ⟨(packedColumn% "boundary-1428.bin" 2), (packedColumn% "boundary-1428.bin" 3)⟩, (packedColumn% "boundary-1428.bin" 4)⟩
def state1432 : State := ⟨⟨(packedColumn% "boundary-1432.bin" 0), (packedColumn% "boundary-1432.bin" 1)⟩, ⟨(packedColumn% "boundary-1432.bin" 2), (packedColumn% "boundary-1432.bin" 3)⟩, (packedColumn% "boundary-1432.bin" 4)⟩
def state1436 : State := ⟨⟨(packedColumn% "boundary-1436.bin" 0), (packedColumn% "boundary-1436.bin" 1)⟩, ⟨(packedColumn% "boundary-1436.bin" 2), (packedColumn% "boundary-1436.bin" 3)⟩, (packedColumn% "boundary-1436.bin" 4)⟩
def state1440 : State := ⟨⟨(packedColumn% "boundary-1440.bin" 0), (packedColumn% "boundary-1440.bin" 1)⟩, ⟨(packedColumn% "boundary-1440.bin" 2), (packedColumn% "boundary-1440.bin" 3)⟩, (packedColumn% "boundary-1440.bin" 4)⟩
def initial : State := state1408
def terminal : State := state1440

theorem segment1408To1412 :
    stoppedRun 1408 state1408 4 = some state1412 :=
  stoppedBatch%

theorem prefixTo1412 :
    stoppedRun 1408 initial 4 = some state1412 :=
  segment1408To1412

theorem segment1412To1416 :
    stoppedRun 1412 state1412 4 = some state1416 :=
  stoppedBatch%

theorem prefixTo1416 :
    stoppedRun 1408 initial 8 = some state1416 :=
  stoppedRun_join (start:=1408) (m:=4) (n:=4)
    prefixTo1412 segment1412To1416

theorem segment1416To1420 :
    stoppedRun 1416 state1416 4 = some state1420 :=
  stoppedBatch%

theorem prefixTo1420 :
    stoppedRun 1408 initial 12 = some state1420 :=
  stoppedRun_join (start:=1408) (m:=8) (n:=4)
    prefixTo1416 segment1416To1420

theorem segment1420To1424 :
    stoppedRun 1420 state1420 4 = some state1424 :=
  stoppedBatch%

theorem prefixTo1424 :
    stoppedRun 1408 initial 16 = some state1424 :=
  stoppedRun_join (start:=1408) (m:=12) (n:=4)
    prefixTo1420 segment1420To1424

theorem segment1424To1428 :
    stoppedRun 1424 state1424 4 = some state1428 :=
  stoppedBatch%

theorem prefixTo1428 :
    stoppedRun 1408 initial 20 = some state1428 :=
  stoppedRun_join (start:=1408) (m:=16) (n:=4)
    prefixTo1424 segment1424To1428

theorem segment1428To1432 :
    stoppedRun 1428 state1428 4 = some state1432 :=
  stoppedBatch%

theorem prefixTo1432 :
    stoppedRun 1408 initial 24 = some state1432 :=
  stoppedRun_join (start:=1408) (m:=20) (n:=4)
    prefixTo1428 segment1428To1432

theorem segment1432To1436 :
    stoppedRun 1432 state1432 4 = some state1436 :=
  stoppedBatch%

theorem prefixTo1436 :
    stoppedRun 1408 initial 28 = some state1436 :=
  stoppedRun_join (start:=1408) (m:=24) (n:=4)
    prefixTo1432 segment1432To1436

theorem segment1436To1440 :
    stoppedRun 1436 state1436 4 = some state1440 :=
  stoppedBatch%

theorem prefixTo1440 :
    stoppedRun 1408 initial 32 = some state1440 :=
  stoppedRun_join (start:=1408) (m:=28) (n:=4)
    prefixTo1436 segment1436To1440

theorem checked : stoppedRun 1408 initial 32 = some terminal :=
  prefixTo1440

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1408To1440
