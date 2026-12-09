import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1120To1152

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1120 : State := ⟨⟨(packedColumn% "boundary-1120.bin" 0), (packedColumn% "boundary-1120.bin" 1)⟩, ⟨(packedColumn% "boundary-1120.bin" 2), (packedColumn% "boundary-1120.bin" 3)⟩, (packedColumn% "boundary-1120.bin" 4)⟩
def state1124 : State := ⟨⟨(packedColumn% "boundary-1124.bin" 0), (packedColumn% "boundary-1124.bin" 1)⟩, ⟨(packedColumn% "boundary-1124.bin" 2), (packedColumn% "boundary-1124.bin" 3)⟩, (packedColumn% "boundary-1124.bin" 4)⟩
def state1128 : State := ⟨⟨(packedColumn% "boundary-1128.bin" 0), (packedColumn% "boundary-1128.bin" 1)⟩, ⟨(packedColumn% "boundary-1128.bin" 2), (packedColumn% "boundary-1128.bin" 3)⟩, (packedColumn% "boundary-1128.bin" 4)⟩
def state1132 : State := ⟨⟨(packedColumn% "boundary-1132.bin" 0), (packedColumn% "boundary-1132.bin" 1)⟩, ⟨(packedColumn% "boundary-1132.bin" 2), (packedColumn% "boundary-1132.bin" 3)⟩, (packedColumn% "boundary-1132.bin" 4)⟩
def state1136 : State := ⟨⟨(packedColumn% "boundary-1136.bin" 0), (packedColumn% "boundary-1136.bin" 1)⟩, ⟨(packedColumn% "boundary-1136.bin" 2), (packedColumn% "boundary-1136.bin" 3)⟩, (packedColumn% "boundary-1136.bin" 4)⟩
def state1140 : State := ⟨⟨(packedColumn% "boundary-1140.bin" 0), (packedColumn% "boundary-1140.bin" 1)⟩, ⟨(packedColumn% "boundary-1140.bin" 2), (packedColumn% "boundary-1140.bin" 3)⟩, (packedColumn% "boundary-1140.bin" 4)⟩
def state1144 : State := ⟨⟨(packedColumn% "boundary-1144.bin" 0), (packedColumn% "boundary-1144.bin" 1)⟩, ⟨(packedColumn% "boundary-1144.bin" 2), (packedColumn% "boundary-1144.bin" 3)⟩, (packedColumn% "boundary-1144.bin" 4)⟩
def state1148 : State := ⟨⟨(packedColumn% "boundary-1148.bin" 0), (packedColumn% "boundary-1148.bin" 1)⟩, ⟨(packedColumn% "boundary-1148.bin" 2), (packedColumn% "boundary-1148.bin" 3)⟩, (packedColumn% "boundary-1148.bin" 4)⟩
def state1152 : State := ⟨⟨(packedColumn% "boundary-1152.bin" 0), (packedColumn% "boundary-1152.bin" 1)⟩, ⟨(packedColumn% "boundary-1152.bin" 2), (packedColumn% "boundary-1152.bin" 3)⟩, (packedColumn% "boundary-1152.bin" 4)⟩
def initial : State := state1120
def terminal : State := state1152

theorem segment1120To1124 :
    stoppedRun 1120 state1120 4 = some state1124 :=
  stoppedBatch%

theorem prefixTo1124 :
    stoppedRun 1120 initial 4 = some state1124 :=
  segment1120To1124

theorem segment1124To1128 :
    stoppedRun 1124 state1124 4 = some state1128 :=
  stoppedBatch%

theorem prefixTo1128 :
    stoppedRun 1120 initial 8 = some state1128 :=
  stoppedRun_join (start:=1120) (m:=4) (n:=4)
    prefixTo1124 segment1124To1128

theorem segment1128To1132 :
    stoppedRun 1128 state1128 4 = some state1132 :=
  stoppedBatch%

theorem prefixTo1132 :
    stoppedRun 1120 initial 12 = some state1132 :=
  stoppedRun_join (start:=1120) (m:=8) (n:=4)
    prefixTo1128 segment1128To1132

theorem segment1132To1136 :
    stoppedRun 1132 state1132 4 = some state1136 :=
  stoppedBatch%

theorem prefixTo1136 :
    stoppedRun 1120 initial 16 = some state1136 :=
  stoppedRun_join (start:=1120) (m:=12) (n:=4)
    prefixTo1132 segment1132To1136

theorem segment1136To1140 :
    stoppedRun 1136 state1136 4 = some state1140 :=
  stoppedBatch%

theorem prefixTo1140 :
    stoppedRun 1120 initial 20 = some state1140 :=
  stoppedRun_join (start:=1120) (m:=16) (n:=4)
    prefixTo1136 segment1136To1140

theorem segment1140To1144 :
    stoppedRun 1140 state1140 4 = some state1144 :=
  stoppedBatch%

theorem prefixTo1144 :
    stoppedRun 1120 initial 24 = some state1144 :=
  stoppedRun_join (start:=1120) (m:=20) (n:=4)
    prefixTo1140 segment1140To1144

theorem segment1144To1148 :
    stoppedRun 1144 state1144 4 = some state1148 :=
  stoppedBatch%

theorem prefixTo1148 :
    stoppedRun 1120 initial 28 = some state1148 :=
  stoppedRun_join (start:=1120) (m:=24) (n:=4)
    prefixTo1144 segment1144To1148

theorem segment1148To1152 :
    stoppedRun 1148 state1148 4 = some state1152 :=
  stoppedBatch%

theorem prefixTo1152 :
    stoppedRun 1120 initial 32 = some state1152 :=
  stoppedRun_join (start:=1120) (m:=28) (n:=4)
    prefixTo1148 segment1148To1152

theorem checked : stoppedRun 1120 initial 32 = some terminal :=
  prefixTo1152

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1120To1152
