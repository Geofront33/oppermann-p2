import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1344To1376

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1344 : State := ⟨⟨(packedColumn% "boundary-1344.bin" 0), (packedColumn% "boundary-1344.bin" 1)⟩, ⟨(packedColumn% "boundary-1344.bin" 2), (packedColumn% "boundary-1344.bin" 3)⟩, (packedColumn% "boundary-1344.bin" 4)⟩
def state1348 : State := ⟨⟨(packedColumn% "boundary-1348.bin" 0), (packedColumn% "boundary-1348.bin" 1)⟩, ⟨(packedColumn% "boundary-1348.bin" 2), (packedColumn% "boundary-1348.bin" 3)⟩, (packedColumn% "boundary-1348.bin" 4)⟩
def state1352 : State := ⟨⟨(packedColumn% "boundary-1352.bin" 0), (packedColumn% "boundary-1352.bin" 1)⟩, ⟨(packedColumn% "boundary-1352.bin" 2), (packedColumn% "boundary-1352.bin" 3)⟩, (packedColumn% "boundary-1352.bin" 4)⟩
def state1356 : State := ⟨⟨(packedColumn% "boundary-1356.bin" 0), (packedColumn% "boundary-1356.bin" 1)⟩, ⟨(packedColumn% "boundary-1356.bin" 2), (packedColumn% "boundary-1356.bin" 3)⟩, (packedColumn% "boundary-1356.bin" 4)⟩
def state1360 : State := ⟨⟨(packedColumn% "boundary-1360.bin" 0), (packedColumn% "boundary-1360.bin" 1)⟩, ⟨(packedColumn% "boundary-1360.bin" 2), (packedColumn% "boundary-1360.bin" 3)⟩, (packedColumn% "boundary-1360.bin" 4)⟩
def state1364 : State := ⟨⟨(packedColumn% "boundary-1364.bin" 0), (packedColumn% "boundary-1364.bin" 1)⟩, ⟨(packedColumn% "boundary-1364.bin" 2), (packedColumn% "boundary-1364.bin" 3)⟩, (packedColumn% "boundary-1364.bin" 4)⟩
def state1368 : State := ⟨⟨(packedColumn% "boundary-1368.bin" 0), (packedColumn% "boundary-1368.bin" 1)⟩, ⟨(packedColumn% "boundary-1368.bin" 2), (packedColumn% "boundary-1368.bin" 3)⟩, (packedColumn% "boundary-1368.bin" 4)⟩
def state1372 : State := ⟨⟨(packedColumn% "boundary-1372.bin" 0), (packedColumn% "boundary-1372.bin" 1)⟩, ⟨(packedColumn% "boundary-1372.bin" 2), (packedColumn% "boundary-1372.bin" 3)⟩, (packedColumn% "boundary-1372.bin" 4)⟩
def state1376 : State := ⟨⟨(packedColumn% "boundary-1376.bin" 0), (packedColumn% "boundary-1376.bin" 1)⟩, ⟨(packedColumn% "boundary-1376.bin" 2), (packedColumn% "boundary-1376.bin" 3)⟩, (packedColumn% "boundary-1376.bin" 4)⟩
def initial : State := state1344
def terminal : State := state1376

theorem segment1344To1348 :
    stoppedRun 1344 state1344 4 = some state1348 :=
  stoppedBatch%

theorem prefixTo1348 :
    stoppedRun 1344 initial 4 = some state1348 :=
  segment1344To1348

theorem segment1348To1352 :
    stoppedRun 1348 state1348 4 = some state1352 :=
  stoppedBatch%

theorem prefixTo1352 :
    stoppedRun 1344 initial 8 = some state1352 :=
  stoppedRun_join (start:=1344) (m:=4) (n:=4)
    prefixTo1348 segment1348To1352

theorem segment1352To1356 :
    stoppedRun 1352 state1352 4 = some state1356 :=
  stoppedBatch%

theorem prefixTo1356 :
    stoppedRun 1344 initial 12 = some state1356 :=
  stoppedRun_join (start:=1344) (m:=8) (n:=4)
    prefixTo1352 segment1352To1356

theorem segment1356To1360 :
    stoppedRun 1356 state1356 4 = some state1360 :=
  stoppedBatch%

theorem prefixTo1360 :
    stoppedRun 1344 initial 16 = some state1360 :=
  stoppedRun_join (start:=1344) (m:=12) (n:=4)
    prefixTo1356 segment1356To1360

theorem segment1360To1364 :
    stoppedRun 1360 state1360 4 = some state1364 :=
  stoppedBatch%

theorem prefixTo1364 :
    stoppedRun 1344 initial 20 = some state1364 :=
  stoppedRun_join (start:=1344) (m:=16) (n:=4)
    prefixTo1360 segment1360To1364

theorem segment1364To1368 :
    stoppedRun 1364 state1364 4 = some state1368 :=
  stoppedBatch%

theorem prefixTo1368 :
    stoppedRun 1344 initial 24 = some state1368 :=
  stoppedRun_join (start:=1344) (m:=20) (n:=4)
    prefixTo1364 segment1364To1368

theorem segment1368To1372 :
    stoppedRun 1368 state1368 4 = some state1372 :=
  stoppedBatch%

theorem prefixTo1372 :
    stoppedRun 1344 initial 28 = some state1372 :=
  stoppedRun_join (start:=1344) (m:=24) (n:=4)
    prefixTo1368 segment1368To1372

theorem segment1372To1376 :
    stoppedRun 1372 state1372 4 = some state1376 :=
  stoppedBatch%

theorem prefixTo1376 :
    stoppedRun 1344 initial 32 = some state1376 :=
  stoppedRun_join (start:=1344) (m:=28) (n:=4)
    prefixTo1372 segment1372To1376

theorem checked : stoppedRun 1344 initial 32 = some terminal :=
  prefixTo1376

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1344To1376
