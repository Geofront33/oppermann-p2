import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1184To1216

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1184 : State := ⟨⟨(packedColumn% "boundary-1184.bin" 0), (packedColumn% "boundary-1184.bin" 1)⟩, ⟨(packedColumn% "boundary-1184.bin" 2), (packedColumn% "boundary-1184.bin" 3)⟩, (packedColumn% "boundary-1184.bin" 4)⟩
def state1188 : State := ⟨⟨(packedColumn% "boundary-1188.bin" 0), (packedColumn% "boundary-1188.bin" 1)⟩, ⟨(packedColumn% "boundary-1188.bin" 2), (packedColumn% "boundary-1188.bin" 3)⟩, (packedColumn% "boundary-1188.bin" 4)⟩
def state1192 : State := ⟨⟨(packedColumn% "boundary-1192.bin" 0), (packedColumn% "boundary-1192.bin" 1)⟩, ⟨(packedColumn% "boundary-1192.bin" 2), (packedColumn% "boundary-1192.bin" 3)⟩, (packedColumn% "boundary-1192.bin" 4)⟩
def state1196 : State := ⟨⟨(packedColumn% "boundary-1196.bin" 0), (packedColumn% "boundary-1196.bin" 1)⟩, ⟨(packedColumn% "boundary-1196.bin" 2), (packedColumn% "boundary-1196.bin" 3)⟩, (packedColumn% "boundary-1196.bin" 4)⟩
def state1200 : State := ⟨⟨(packedColumn% "boundary-1200.bin" 0), (packedColumn% "boundary-1200.bin" 1)⟩, ⟨(packedColumn% "boundary-1200.bin" 2), (packedColumn% "boundary-1200.bin" 3)⟩, (packedColumn% "boundary-1200.bin" 4)⟩
def state1204 : State := ⟨⟨(packedColumn% "boundary-1204.bin" 0), (packedColumn% "boundary-1204.bin" 1)⟩, ⟨(packedColumn% "boundary-1204.bin" 2), (packedColumn% "boundary-1204.bin" 3)⟩, (packedColumn% "boundary-1204.bin" 4)⟩
def state1208 : State := ⟨⟨(packedColumn% "boundary-1208.bin" 0), (packedColumn% "boundary-1208.bin" 1)⟩, ⟨(packedColumn% "boundary-1208.bin" 2), (packedColumn% "boundary-1208.bin" 3)⟩, (packedColumn% "boundary-1208.bin" 4)⟩
def state1212 : State := ⟨⟨(packedColumn% "boundary-1212.bin" 0), (packedColumn% "boundary-1212.bin" 1)⟩, ⟨(packedColumn% "boundary-1212.bin" 2), (packedColumn% "boundary-1212.bin" 3)⟩, (packedColumn% "boundary-1212.bin" 4)⟩
def state1216 : State := ⟨⟨(packedColumn% "boundary-1216.bin" 0), (packedColumn% "boundary-1216.bin" 1)⟩, ⟨(packedColumn% "boundary-1216.bin" 2), (packedColumn% "boundary-1216.bin" 3)⟩, (packedColumn% "boundary-1216.bin" 4)⟩
def initial : State := state1184
def terminal : State := state1216

theorem segment1184To1188 :
    stoppedRun 1184 state1184 4 = some state1188 :=
  stoppedBatch%

theorem prefixTo1188 :
    stoppedRun 1184 initial 4 = some state1188 :=
  segment1184To1188

theorem segment1188To1192 :
    stoppedRun 1188 state1188 4 = some state1192 :=
  stoppedBatch%

theorem prefixTo1192 :
    stoppedRun 1184 initial 8 = some state1192 :=
  stoppedRun_join (start:=1184) (m:=4) (n:=4)
    prefixTo1188 segment1188To1192

theorem segment1192To1196 :
    stoppedRun 1192 state1192 4 = some state1196 :=
  stoppedBatch%

theorem prefixTo1196 :
    stoppedRun 1184 initial 12 = some state1196 :=
  stoppedRun_join (start:=1184) (m:=8) (n:=4)
    prefixTo1192 segment1192To1196

theorem segment1196To1200 :
    stoppedRun 1196 state1196 4 = some state1200 :=
  stoppedBatch%

theorem prefixTo1200 :
    stoppedRun 1184 initial 16 = some state1200 :=
  stoppedRun_join (start:=1184) (m:=12) (n:=4)
    prefixTo1196 segment1196To1200

theorem segment1200To1204 :
    stoppedRun 1200 state1200 4 = some state1204 :=
  stoppedBatch%

theorem prefixTo1204 :
    stoppedRun 1184 initial 20 = some state1204 :=
  stoppedRun_join (start:=1184) (m:=16) (n:=4)
    prefixTo1200 segment1200To1204

theorem segment1204To1208 :
    stoppedRun 1204 state1204 4 = some state1208 :=
  stoppedBatch%

theorem prefixTo1208 :
    stoppedRun 1184 initial 24 = some state1208 :=
  stoppedRun_join (start:=1184) (m:=20) (n:=4)
    prefixTo1204 segment1204To1208

theorem segment1208To1212 :
    stoppedRun 1208 state1208 4 = some state1212 :=
  stoppedBatch%

theorem prefixTo1212 :
    stoppedRun 1184 initial 28 = some state1212 :=
  stoppedRun_join (start:=1184) (m:=24) (n:=4)
    prefixTo1208 segment1208To1212

theorem segment1212To1216 :
    stoppedRun 1212 state1212 4 = some state1216 :=
  stoppedBatch%

theorem prefixTo1216 :
    stoppedRun 1184 initial 32 = some state1216 :=
  stoppedRun_join (start:=1184) (m:=28) (n:=4)
    prefixTo1212 segment1212To1216

theorem checked : stoppedRun 1184 initial 32 = some terminal :=
  prefixTo1216

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1184To1216
