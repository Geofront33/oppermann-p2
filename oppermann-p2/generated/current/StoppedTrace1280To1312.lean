import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1280To1312

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1280 : State := ⟨⟨(packedColumn% "boundary-1280.bin" 0), (packedColumn% "boundary-1280.bin" 1)⟩, ⟨(packedColumn% "boundary-1280.bin" 2), (packedColumn% "boundary-1280.bin" 3)⟩, (packedColumn% "boundary-1280.bin" 4)⟩
def state1284 : State := ⟨⟨(packedColumn% "boundary-1284.bin" 0), (packedColumn% "boundary-1284.bin" 1)⟩, ⟨(packedColumn% "boundary-1284.bin" 2), (packedColumn% "boundary-1284.bin" 3)⟩, (packedColumn% "boundary-1284.bin" 4)⟩
def state1288 : State := ⟨⟨(packedColumn% "boundary-1288.bin" 0), (packedColumn% "boundary-1288.bin" 1)⟩, ⟨(packedColumn% "boundary-1288.bin" 2), (packedColumn% "boundary-1288.bin" 3)⟩, (packedColumn% "boundary-1288.bin" 4)⟩
def state1292 : State := ⟨⟨(packedColumn% "boundary-1292.bin" 0), (packedColumn% "boundary-1292.bin" 1)⟩, ⟨(packedColumn% "boundary-1292.bin" 2), (packedColumn% "boundary-1292.bin" 3)⟩, (packedColumn% "boundary-1292.bin" 4)⟩
def state1296 : State := ⟨⟨(packedColumn% "boundary-1296.bin" 0), (packedColumn% "boundary-1296.bin" 1)⟩, ⟨(packedColumn% "boundary-1296.bin" 2), (packedColumn% "boundary-1296.bin" 3)⟩, (packedColumn% "boundary-1296.bin" 4)⟩
def state1300 : State := ⟨⟨(packedColumn% "boundary-1300.bin" 0), (packedColumn% "boundary-1300.bin" 1)⟩, ⟨(packedColumn% "boundary-1300.bin" 2), (packedColumn% "boundary-1300.bin" 3)⟩, (packedColumn% "boundary-1300.bin" 4)⟩
def state1304 : State := ⟨⟨(packedColumn% "boundary-1304.bin" 0), (packedColumn% "boundary-1304.bin" 1)⟩, ⟨(packedColumn% "boundary-1304.bin" 2), (packedColumn% "boundary-1304.bin" 3)⟩, (packedColumn% "boundary-1304.bin" 4)⟩
def state1308 : State := ⟨⟨(packedColumn% "boundary-1308.bin" 0), (packedColumn% "boundary-1308.bin" 1)⟩, ⟨(packedColumn% "boundary-1308.bin" 2), (packedColumn% "boundary-1308.bin" 3)⟩, (packedColumn% "boundary-1308.bin" 4)⟩
def state1312 : State := ⟨⟨(packedColumn% "boundary-1312.bin" 0), (packedColumn% "boundary-1312.bin" 1)⟩, ⟨(packedColumn% "boundary-1312.bin" 2), (packedColumn% "boundary-1312.bin" 3)⟩, (packedColumn% "boundary-1312.bin" 4)⟩
def initial : State := state1280
def terminal : State := state1312

theorem segment1280To1284 :
    stoppedRun 1280 state1280 4 = some state1284 :=
  stoppedBatch%

theorem prefixTo1284 :
    stoppedRun 1280 initial 4 = some state1284 :=
  segment1280To1284

theorem segment1284To1288 :
    stoppedRun 1284 state1284 4 = some state1288 :=
  stoppedBatch%

theorem prefixTo1288 :
    stoppedRun 1280 initial 8 = some state1288 :=
  stoppedRun_join (start:=1280) (m:=4) (n:=4)
    prefixTo1284 segment1284To1288

theorem segment1288To1292 :
    stoppedRun 1288 state1288 4 = some state1292 :=
  stoppedBatch%

theorem prefixTo1292 :
    stoppedRun 1280 initial 12 = some state1292 :=
  stoppedRun_join (start:=1280) (m:=8) (n:=4)
    prefixTo1288 segment1288To1292

theorem segment1292To1296 :
    stoppedRun 1292 state1292 4 = some state1296 :=
  stoppedBatch%

theorem prefixTo1296 :
    stoppedRun 1280 initial 16 = some state1296 :=
  stoppedRun_join (start:=1280) (m:=12) (n:=4)
    prefixTo1292 segment1292To1296

theorem segment1296To1300 :
    stoppedRun 1296 state1296 4 = some state1300 :=
  stoppedBatch%

theorem prefixTo1300 :
    stoppedRun 1280 initial 20 = some state1300 :=
  stoppedRun_join (start:=1280) (m:=16) (n:=4)
    prefixTo1296 segment1296To1300

theorem segment1300To1304 :
    stoppedRun 1300 state1300 4 = some state1304 :=
  stoppedBatch%

theorem prefixTo1304 :
    stoppedRun 1280 initial 24 = some state1304 :=
  stoppedRun_join (start:=1280) (m:=20) (n:=4)
    prefixTo1300 segment1300To1304

theorem segment1304To1308 :
    stoppedRun 1304 state1304 4 = some state1308 :=
  stoppedBatch%

theorem prefixTo1308 :
    stoppedRun 1280 initial 28 = some state1308 :=
  stoppedRun_join (start:=1280) (m:=24) (n:=4)
    prefixTo1304 segment1304To1308

theorem segment1308To1312 :
    stoppedRun 1308 state1308 4 = some state1312 :=
  stoppedBatch%

theorem prefixTo1312 :
    stoppedRun 1280 initial 32 = some state1312 :=
  stoppedRun_join (start:=1280) (m:=28) (n:=4)
    prefixTo1308 segment1308To1312

theorem checked : stoppedRun 1280 initial 32 = some terminal :=
  prefixTo1312

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1280To1312
