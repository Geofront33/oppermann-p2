import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1248To1280

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1248 : State := ⟨⟨(packedColumn% "boundary-1248.bin" 0), (packedColumn% "boundary-1248.bin" 1)⟩, ⟨(packedColumn% "boundary-1248.bin" 2), (packedColumn% "boundary-1248.bin" 3)⟩, (packedColumn% "boundary-1248.bin" 4)⟩
def state1252 : State := ⟨⟨(packedColumn% "boundary-1252.bin" 0), (packedColumn% "boundary-1252.bin" 1)⟩, ⟨(packedColumn% "boundary-1252.bin" 2), (packedColumn% "boundary-1252.bin" 3)⟩, (packedColumn% "boundary-1252.bin" 4)⟩
def state1256 : State := ⟨⟨(packedColumn% "boundary-1256.bin" 0), (packedColumn% "boundary-1256.bin" 1)⟩, ⟨(packedColumn% "boundary-1256.bin" 2), (packedColumn% "boundary-1256.bin" 3)⟩, (packedColumn% "boundary-1256.bin" 4)⟩
def state1260 : State := ⟨⟨(packedColumn% "boundary-1260.bin" 0), (packedColumn% "boundary-1260.bin" 1)⟩, ⟨(packedColumn% "boundary-1260.bin" 2), (packedColumn% "boundary-1260.bin" 3)⟩, (packedColumn% "boundary-1260.bin" 4)⟩
def state1264 : State := ⟨⟨(packedColumn% "boundary-1264.bin" 0), (packedColumn% "boundary-1264.bin" 1)⟩, ⟨(packedColumn% "boundary-1264.bin" 2), (packedColumn% "boundary-1264.bin" 3)⟩, (packedColumn% "boundary-1264.bin" 4)⟩
def state1268 : State := ⟨⟨(packedColumn% "boundary-1268.bin" 0), (packedColumn% "boundary-1268.bin" 1)⟩, ⟨(packedColumn% "boundary-1268.bin" 2), (packedColumn% "boundary-1268.bin" 3)⟩, (packedColumn% "boundary-1268.bin" 4)⟩
def state1272 : State := ⟨⟨(packedColumn% "boundary-1272.bin" 0), (packedColumn% "boundary-1272.bin" 1)⟩, ⟨(packedColumn% "boundary-1272.bin" 2), (packedColumn% "boundary-1272.bin" 3)⟩, (packedColumn% "boundary-1272.bin" 4)⟩
def state1276 : State := ⟨⟨(packedColumn% "boundary-1276.bin" 0), (packedColumn% "boundary-1276.bin" 1)⟩, ⟨(packedColumn% "boundary-1276.bin" 2), (packedColumn% "boundary-1276.bin" 3)⟩, (packedColumn% "boundary-1276.bin" 4)⟩
def state1280 : State := ⟨⟨(packedColumn% "boundary-1280.bin" 0), (packedColumn% "boundary-1280.bin" 1)⟩, ⟨(packedColumn% "boundary-1280.bin" 2), (packedColumn% "boundary-1280.bin" 3)⟩, (packedColumn% "boundary-1280.bin" 4)⟩
def initial : State := state1248
def terminal : State := state1280

theorem segment1248To1252 :
    stoppedRun 1248 state1248 4 = some state1252 :=
  stoppedBatch%

theorem prefixTo1252 :
    stoppedRun 1248 initial 4 = some state1252 :=
  segment1248To1252

theorem segment1252To1256 :
    stoppedRun 1252 state1252 4 = some state1256 :=
  stoppedBatch%

theorem prefixTo1256 :
    stoppedRun 1248 initial 8 = some state1256 :=
  stoppedRun_join (start:=1248) (m:=4) (n:=4)
    prefixTo1252 segment1252To1256

theorem segment1256To1260 :
    stoppedRun 1256 state1256 4 = some state1260 :=
  stoppedBatch%

theorem prefixTo1260 :
    stoppedRun 1248 initial 12 = some state1260 :=
  stoppedRun_join (start:=1248) (m:=8) (n:=4)
    prefixTo1256 segment1256To1260

theorem segment1260To1264 :
    stoppedRun 1260 state1260 4 = some state1264 :=
  stoppedBatch%

theorem prefixTo1264 :
    stoppedRun 1248 initial 16 = some state1264 :=
  stoppedRun_join (start:=1248) (m:=12) (n:=4)
    prefixTo1260 segment1260To1264

theorem segment1264To1268 :
    stoppedRun 1264 state1264 4 = some state1268 :=
  stoppedBatch%

theorem prefixTo1268 :
    stoppedRun 1248 initial 20 = some state1268 :=
  stoppedRun_join (start:=1248) (m:=16) (n:=4)
    prefixTo1264 segment1264To1268

theorem segment1268To1272 :
    stoppedRun 1268 state1268 4 = some state1272 :=
  stoppedBatch%

theorem prefixTo1272 :
    stoppedRun 1248 initial 24 = some state1272 :=
  stoppedRun_join (start:=1248) (m:=20) (n:=4)
    prefixTo1268 segment1268To1272

theorem segment1272To1276 :
    stoppedRun 1272 state1272 4 = some state1276 :=
  stoppedBatch%

theorem prefixTo1276 :
    stoppedRun 1248 initial 28 = some state1276 :=
  stoppedRun_join (start:=1248) (m:=24) (n:=4)
    prefixTo1272 segment1272To1276

theorem segment1276To1280 :
    stoppedRun 1276 state1276 4 = some state1280 :=
  stoppedBatch%

theorem prefixTo1280 :
    stoppedRun 1248 initial 32 = some state1280 :=
  stoppedRun_join (start:=1248) (m:=28) (n:=4)
    prefixTo1276 segment1276To1280

theorem checked : stoppedRun 1248 initial 32 = some terminal :=
  prefixTo1280

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1248To1280
