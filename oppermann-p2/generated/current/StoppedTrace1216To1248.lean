import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1216To1248

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1216 : State := ⟨⟨(packedColumn% "boundary-1216.bin" 0), (packedColumn% "boundary-1216.bin" 1)⟩, ⟨(packedColumn% "boundary-1216.bin" 2), (packedColumn% "boundary-1216.bin" 3)⟩, (packedColumn% "boundary-1216.bin" 4)⟩
def state1220 : State := ⟨⟨(packedColumn% "boundary-1220.bin" 0), (packedColumn% "boundary-1220.bin" 1)⟩, ⟨(packedColumn% "boundary-1220.bin" 2), (packedColumn% "boundary-1220.bin" 3)⟩, (packedColumn% "boundary-1220.bin" 4)⟩
def state1224 : State := ⟨⟨(packedColumn% "boundary-1224.bin" 0), (packedColumn% "boundary-1224.bin" 1)⟩, ⟨(packedColumn% "boundary-1224.bin" 2), (packedColumn% "boundary-1224.bin" 3)⟩, (packedColumn% "boundary-1224.bin" 4)⟩
def state1228 : State := ⟨⟨(packedColumn% "boundary-1228.bin" 0), (packedColumn% "boundary-1228.bin" 1)⟩, ⟨(packedColumn% "boundary-1228.bin" 2), (packedColumn% "boundary-1228.bin" 3)⟩, (packedColumn% "boundary-1228.bin" 4)⟩
def state1232 : State := ⟨⟨(packedColumn% "boundary-1232.bin" 0), (packedColumn% "boundary-1232.bin" 1)⟩, ⟨(packedColumn% "boundary-1232.bin" 2), (packedColumn% "boundary-1232.bin" 3)⟩, (packedColumn% "boundary-1232.bin" 4)⟩
def state1236 : State := ⟨⟨(packedColumn% "boundary-1236.bin" 0), (packedColumn% "boundary-1236.bin" 1)⟩, ⟨(packedColumn% "boundary-1236.bin" 2), (packedColumn% "boundary-1236.bin" 3)⟩, (packedColumn% "boundary-1236.bin" 4)⟩
def state1240 : State := ⟨⟨(packedColumn% "boundary-1240.bin" 0), (packedColumn% "boundary-1240.bin" 1)⟩, ⟨(packedColumn% "boundary-1240.bin" 2), (packedColumn% "boundary-1240.bin" 3)⟩, (packedColumn% "boundary-1240.bin" 4)⟩
def state1244 : State := ⟨⟨(packedColumn% "boundary-1244.bin" 0), (packedColumn% "boundary-1244.bin" 1)⟩, ⟨(packedColumn% "boundary-1244.bin" 2), (packedColumn% "boundary-1244.bin" 3)⟩, (packedColumn% "boundary-1244.bin" 4)⟩
def state1248 : State := ⟨⟨(packedColumn% "boundary-1248.bin" 0), (packedColumn% "boundary-1248.bin" 1)⟩, ⟨(packedColumn% "boundary-1248.bin" 2), (packedColumn% "boundary-1248.bin" 3)⟩, (packedColumn% "boundary-1248.bin" 4)⟩
def initial : State := state1216
def terminal : State := state1248

theorem segment1216To1220 :
    stoppedRun 1216 state1216 4 = some state1220 :=
  stoppedBatch%

theorem prefixTo1220 :
    stoppedRun 1216 initial 4 = some state1220 :=
  segment1216To1220

theorem segment1220To1224 :
    stoppedRun 1220 state1220 4 = some state1224 :=
  stoppedBatch%

theorem prefixTo1224 :
    stoppedRun 1216 initial 8 = some state1224 :=
  stoppedRun_join (start:=1216) (m:=4) (n:=4)
    prefixTo1220 segment1220To1224

theorem segment1224To1228 :
    stoppedRun 1224 state1224 4 = some state1228 :=
  stoppedBatch%

theorem prefixTo1228 :
    stoppedRun 1216 initial 12 = some state1228 :=
  stoppedRun_join (start:=1216) (m:=8) (n:=4)
    prefixTo1224 segment1224To1228

theorem segment1228To1232 :
    stoppedRun 1228 state1228 4 = some state1232 :=
  stoppedBatch%

theorem prefixTo1232 :
    stoppedRun 1216 initial 16 = some state1232 :=
  stoppedRun_join (start:=1216) (m:=12) (n:=4)
    prefixTo1228 segment1228To1232

theorem segment1232To1236 :
    stoppedRun 1232 state1232 4 = some state1236 :=
  stoppedBatch%

theorem prefixTo1236 :
    stoppedRun 1216 initial 20 = some state1236 :=
  stoppedRun_join (start:=1216) (m:=16) (n:=4)
    prefixTo1232 segment1232To1236

theorem segment1236To1240 :
    stoppedRun 1236 state1236 4 = some state1240 :=
  stoppedBatch%

theorem prefixTo1240 :
    stoppedRun 1216 initial 24 = some state1240 :=
  stoppedRun_join (start:=1216) (m:=20) (n:=4)
    prefixTo1236 segment1236To1240

theorem segment1240To1244 :
    stoppedRun 1240 state1240 4 = some state1244 :=
  stoppedBatch%

theorem prefixTo1244 :
    stoppedRun 1216 initial 28 = some state1244 :=
  stoppedRun_join (start:=1216) (m:=24) (n:=4)
    prefixTo1240 segment1240To1244

theorem segment1244To1248 :
    stoppedRun 1244 state1244 4 = some state1248 :=
  stoppedBatch%

theorem prefixTo1248 :
    stoppedRun 1216 initial 32 = some state1248 :=
  stoppedRun_join (start:=1216) (m:=28) (n:=4)
    prefixTo1244 segment1244To1248

theorem checked : stoppedRun 1216 initial 32 = some terminal :=
  prefixTo1248

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1216To1248
