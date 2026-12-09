import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1152To1184

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1152 : State := ⟨⟨(packedColumn% "boundary-1152.bin" 0), (packedColumn% "boundary-1152.bin" 1)⟩, ⟨(packedColumn% "boundary-1152.bin" 2), (packedColumn% "boundary-1152.bin" 3)⟩, (packedColumn% "boundary-1152.bin" 4)⟩
def state1156 : State := ⟨⟨(packedColumn% "boundary-1156.bin" 0), (packedColumn% "boundary-1156.bin" 1)⟩, ⟨(packedColumn% "boundary-1156.bin" 2), (packedColumn% "boundary-1156.bin" 3)⟩, (packedColumn% "boundary-1156.bin" 4)⟩
def state1160 : State := ⟨⟨(packedColumn% "boundary-1160.bin" 0), (packedColumn% "boundary-1160.bin" 1)⟩, ⟨(packedColumn% "boundary-1160.bin" 2), (packedColumn% "boundary-1160.bin" 3)⟩, (packedColumn% "boundary-1160.bin" 4)⟩
def state1164 : State := ⟨⟨(packedColumn% "boundary-1164.bin" 0), (packedColumn% "boundary-1164.bin" 1)⟩, ⟨(packedColumn% "boundary-1164.bin" 2), (packedColumn% "boundary-1164.bin" 3)⟩, (packedColumn% "boundary-1164.bin" 4)⟩
def state1168 : State := ⟨⟨(packedColumn% "boundary-1168.bin" 0), (packedColumn% "boundary-1168.bin" 1)⟩, ⟨(packedColumn% "boundary-1168.bin" 2), (packedColumn% "boundary-1168.bin" 3)⟩, (packedColumn% "boundary-1168.bin" 4)⟩
def state1172 : State := ⟨⟨(packedColumn% "boundary-1172.bin" 0), (packedColumn% "boundary-1172.bin" 1)⟩, ⟨(packedColumn% "boundary-1172.bin" 2), (packedColumn% "boundary-1172.bin" 3)⟩, (packedColumn% "boundary-1172.bin" 4)⟩
def state1176 : State := ⟨⟨(packedColumn% "boundary-1176.bin" 0), (packedColumn% "boundary-1176.bin" 1)⟩, ⟨(packedColumn% "boundary-1176.bin" 2), (packedColumn% "boundary-1176.bin" 3)⟩, (packedColumn% "boundary-1176.bin" 4)⟩
def state1180 : State := ⟨⟨(packedColumn% "boundary-1180.bin" 0), (packedColumn% "boundary-1180.bin" 1)⟩, ⟨(packedColumn% "boundary-1180.bin" 2), (packedColumn% "boundary-1180.bin" 3)⟩, (packedColumn% "boundary-1180.bin" 4)⟩
def state1184 : State := ⟨⟨(packedColumn% "boundary-1184.bin" 0), (packedColumn% "boundary-1184.bin" 1)⟩, ⟨(packedColumn% "boundary-1184.bin" 2), (packedColumn% "boundary-1184.bin" 3)⟩, (packedColumn% "boundary-1184.bin" 4)⟩
def initial : State := state1152
def terminal : State := state1184

theorem segment1152To1156 :
    stoppedRun 1152 state1152 4 = some state1156 :=
  stoppedBatch%

theorem prefixTo1156 :
    stoppedRun 1152 initial 4 = some state1156 :=
  segment1152To1156

theorem segment1156To1160 :
    stoppedRun 1156 state1156 4 = some state1160 :=
  stoppedBatch%

theorem prefixTo1160 :
    stoppedRun 1152 initial 8 = some state1160 :=
  stoppedRun_join (start:=1152) (m:=4) (n:=4)
    prefixTo1156 segment1156To1160

theorem segment1160To1164 :
    stoppedRun 1160 state1160 4 = some state1164 :=
  stoppedBatch%

theorem prefixTo1164 :
    stoppedRun 1152 initial 12 = some state1164 :=
  stoppedRun_join (start:=1152) (m:=8) (n:=4)
    prefixTo1160 segment1160To1164

theorem segment1164To1168 :
    stoppedRun 1164 state1164 4 = some state1168 :=
  stoppedBatch%

theorem prefixTo1168 :
    stoppedRun 1152 initial 16 = some state1168 :=
  stoppedRun_join (start:=1152) (m:=12) (n:=4)
    prefixTo1164 segment1164To1168

theorem segment1168To1172 :
    stoppedRun 1168 state1168 4 = some state1172 :=
  stoppedBatch%

theorem prefixTo1172 :
    stoppedRun 1152 initial 20 = some state1172 :=
  stoppedRun_join (start:=1152) (m:=16) (n:=4)
    prefixTo1168 segment1168To1172

theorem segment1172To1176 :
    stoppedRun 1172 state1172 4 = some state1176 :=
  stoppedBatch%

theorem prefixTo1176 :
    stoppedRun 1152 initial 24 = some state1176 :=
  stoppedRun_join (start:=1152) (m:=20) (n:=4)
    prefixTo1172 segment1172To1176

theorem segment1176To1180 :
    stoppedRun 1176 state1176 4 = some state1180 :=
  stoppedBatch%

theorem prefixTo1180 :
    stoppedRun 1152 initial 28 = some state1180 :=
  stoppedRun_join (start:=1152) (m:=24) (n:=4)
    prefixTo1176 segment1176To1180

theorem segment1180To1184 :
    stoppedRun 1180 state1180 4 = some state1184 :=
  stoppedBatch%

theorem prefixTo1184 :
    stoppedRun 1152 initial 32 = some state1184 :=
  stoppedRun_join (start:=1152) (m:=28) (n:=4)
    prefixTo1180 segment1180To1184

theorem checked : stoppedRun 1152 initial 32 = some terminal :=
  prefixTo1184

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1152To1184
