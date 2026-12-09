import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1312To1344

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1312 : State := ⟨⟨(packedColumn% "boundary-1312.bin" 0), (packedColumn% "boundary-1312.bin" 1)⟩, ⟨(packedColumn% "boundary-1312.bin" 2), (packedColumn% "boundary-1312.bin" 3)⟩, (packedColumn% "boundary-1312.bin" 4)⟩
def state1316 : State := ⟨⟨(packedColumn% "boundary-1316.bin" 0), (packedColumn% "boundary-1316.bin" 1)⟩, ⟨(packedColumn% "boundary-1316.bin" 2), (packedColumn% "boundary-1316.bin" 3)⟩, (packedColumn% "boundary-1316.bin" 4)⟩
def state1320 : State := ⟨⟨(packedColumn% "boundary-1320.bin" 0), (packedColumn% "boundary-1320.bin" 1)⟩, ⟨(packedColumn% "boundary-1320.bin" 2), (packedColumn% "boundary-1320.bin" 3)⟩, (packedColumn% "boundary-1320.bin" 4)⟩
def state1324 : State := ⟨⟨(packedColumn% "boundary-1324.bin" 0), (packedColumn% "boundary-1324.bin" 1)⟩, ⟨(packedColumn% "boundary-1324.bin" 2), (packedColumn% "boundary-1324.bin" 3)⟩, (packedColumn% "boundary-1324.bin" 4)⟩
def state1328 : State := ⟨⟨(packedColumn% "boundary-1328.bin" 0), (packedColumn% "boundary-1328.bin" 1)⟩, ⟨(packedColumn% "boundary-1328.bin" 2), (packedColumn% "boundary-1328.bin" 3)⟩, (packedColumn% "boundary-1328.bin" 4)⟩
def state1332 : State := ⟨⟨(packedColumn% "boundary-1332.bin" 0), (packedColumn% "boundary-1332.bin" 1)⟩, ⟨(packedColumn% "boundary-1332.bin" 2), (packedColumn% "boundary-1332.bin" 3)⟩, (packedColumn% "boundary-1332.bin" 4)⟩
def state1336 : State := ⟨⟨(packedColumn% "boundary-1336.bin" 0), (packedColumn% "boundary-1336.bin" 1)⟩, ⟨(packedColumn% "boundary-1336.bin" 2), (packedColumn% "boundary-1336.bin" 3)⟩, (packedColumn% "boundary-1336.bin" 4)⟩
def state1340 : State := ⟨⟨(packedColumn% "boundary-1340.bin" 0), (packedColumn% "boundary-1340.bin" 1)⟩, ⟨(packedColumn% "boundary-1340.bin" 2), (packedColumn% "boundary-1340.bin" 3)⟩, (packedColumn% "boundary-1340.bin" 4)⟩
def state1344 : State := ⟨⟨(packedColumn% "boundary-1344.bin" 0), (packedColumn% "boundary-1344.bin" 1)⟩, ⟨(packedColumn% "boundary-1344.bin" 2), (packedColumn% "boundary-1344.bin" 3)⟩, (packedColumn% "boundary-1344.bin" 4)⟩
def initial : State := state1312
def terminal : State := state1344

theorem segment1312To1316 :
    stoppedRun 1312 state1312 4 = some state1316 :=
  stoppedBatch%

theorem prefixTo1316 :
    stoppedRun 1312 initial 4 = some state1316 :=
  segment1312To1316

theorem segment1316To1320 :
    stoppedRun 1316 state1316 4 = some state1320 :=
  stoppedBatch%

theorem prefixTo1320 :
    stoppedRun 1312 initial 8 = some state1320 :=
  stoppedRun_join (start:=1312) (m:=4) (n:=4)
    prefixTo1316 segment1316To1320

theorem segment1320To1324 :
    stoppedRun 1320 state1320 4 = some state1324 :=
  stoppedBatch%

theorem prefixTo1324 :
    stoppedRun 1312 initial 12 = some state1324 :=
  stoppedRun_join (start:=1312) (m:=8) (n:=4)
    prefixTo1320 segment1320To1324

theorem segment1324To1328 :
    stoppedRun 1324 state1324 4 = some state1328 :=
  stoppedBatch%

theorem prefixTo1328 :
    stoppedRun 1312 initial 16 = some state1328 :=
  stoppedRun_join (start:=1312) (m:=12) (n:=4)
    prefixTo1324 segment1324To1328

theorem segment1328To1332 :
    stoppedRun 1328 state1328 4 = some state1332 :=
  stoppedBatch%

theorem prefixTo1332 :
    stoppedRun 1312 initial 20 = some state1332 :=
  stoppedRun_join (start:=1312) (m:=16) (n:=4)
    prefixTo1328 segment1328To1332

theorem segment1332To1336 :
    stoppedRun 1332 state1332 4 = some state1336 :=
  stoppedBatch%

theorem prefixTo1336 :
    stoppedRun 1312 initial 24 = some state1336 :=
  stoppedRun_join (start:=1312) (m:=20) (n:=4)
    prefixTo1332 segment1332To1336

theorem segment1336To1340 :
    stoppedRun 1336 state1336 4 = some state1340 :=
  stoppedBatch%

theorem prefixTo1340 :
    stoppedRun 1312 initial 28 = some state1340 :=
  stoppedRun_join (start:=1312) (m:=24) (n:=4)
    prefixTo1336 segment1336To1340

theorem segment1340To1344 :
    stoppedRun 1340 state1340 4 = some state1344 :=
  stoppedBatch%

theorem prefixTo1344 :
    stoppedRun 1312 initial 32 = some state1344 :=
  stoppedRun_join (start:=1312) (m:=28) (n:=4)
    prefixTo1340 segment1340To1344

theorem checked : stoppedRun 1312 initial 32 = some terminal :=
  prefixTo1344

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1312To1344
