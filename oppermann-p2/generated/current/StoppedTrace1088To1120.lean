import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1088To1120

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1088 : State := ⟨⟨(packedColumn% "boundary-1088.bin" 0), (packedColumn% "boundary-1088.bin" 1)⟩, ⟨(packedColumn% "boundary-1088.bin" 2), (packedColumn% "boundary-1088.bin" 3)⟩, (packedColumn% "boundary-1088.bin" 4)⟩
def state1092 : State := ⟨⟨(packedColumn% "boundary-1092.bin" 0), (packedColumn% "boundary-1092.bin" 1)⟩, ⟨(packedColumn% "boundary-1092.bin" 2), (packedColumn% "boundary-1092.bin" 3)⟩, (packedColumn% "boundary-1092.bin" 4)⟩
def state1096 : State := ⟨⟨(packedColumn% "boundary-1096.bin" 0), (packedColumn% "boundary-1096.bin" 1)⟩, ⟨(packedColumn% "boundary-1096.bin" 2), (packedColumn% "boundary-1096.bin" 3)⟩, (packedColumn% "boundary-1096.bin" 4)⟩
def state1100 : State := ⟨⟨(packedColumn% "boundary-1100.bin" 0), (packedColumn% "boundary-1100.bin" 1)⟩, ⟨(packedColumn% "boundary-1100.bin" 2), (packedColumn% "boundary-1100.bin" 3)⟩, (packedColumn% "boundary-1100.bin" 4)⟩
def state1104 : State := ⟨⟨(packedColumn% "boundary-1104.bin" 0), (packedColumn% "boundary-1104.bin" 1)⟩, ⟨(packedColumn% "boundary-1104.bin" 2), (packedColumn% "boundary-1104.bin" 3)⟩, (packedColumn% "boundary-1104.bin" 4)⟩
def state1108 : State := ⟨⟨(packedColumn% "boundary-1108.bin" 0), (packedColumn% "boundary-1108.bin" 1)⟩, ⟨(packedColumn% "boundary-1108.bin" 2), (packedColumn% "boundary-1108.bin" 3)⟩, (packedColumn% "boundary-1108.bin" 4)⟩
def state1112 : State := ⟨⟨(packedColumn% "boundary-1112.bin" 0), (packedColumn% "boundary-1112.bin" 1)⟩, ⟨(packedColumn% "boundary-1112.bin" 2), (packedColumn% "boundary-1112.bin" 3)⟩, (packedColumn% "boundary-1112.bin" 4)⟩
def state1116 : State := ⟨⟨(packedColumn% "boundary-1116.bin" 0), (packedColumn% "boundary-1116.bin" 1)⟩, ⟨(packedColumn% "boundary-1116.bin" 2), (packedColumn% "boundary-1116.bin" 3)⟩, (packedColumn% "boundary-1116.bin" 4)⟩
def state1120 : State := ⟨⟨(packedColumn% "boundary-1120.bin" 0), (packedColumn% "boundary-1120.bin" 1)⟩, ⟨(packedColumn% "boundary-1120.bin" 2), (packedColumn% "boundary-1120.bin" 3)⟩, (packedColumn% "boundary-1120.bin" 4)⟩
def initial : State := state1088
def terminal : State := state1120

theorem segment1088To1092 :
    stoppedRun 1088 state1088 4 = some state1092 :=
  stoppedBatch%

theorem prefixTo1092 :
    stoppedRun 1088 initial 4 = some state1092 :=
  segment1088To1092

theorem segment1092To1096 :
    stoppedRun 1092 state1092 4 = some state1096 :=
  stoppedBatch%

theorem prefixTo1096 :
    stoppedRun 1088 initial 8 = some state1096 :=
  stoppedRun_join (start:=1088) (m:=4) (n:=4)
    prefixTo1092 segment1092To1096

theorem segment1096To1100 :
    stoppedRun 1096 state1096 4 = some state1100 :=
  stoppedBatch%

theorem prefixTo1100 :
    stoppedRun 1088 initial 12 = some state1100 :=
  stoppedRun_join (start:=1088) (m:=8) (n:=4)
    prefixTo1096 segment1096To1100

theorem segment1100To1104 :
    stoppedRun 1100 state1100 4 = some state1104 :=
  stoppedBatch%

theorem prefixTo1104 :
    stoppedRun 1088 initial 16 = some state1104 :=
  stoppedRun_join (start:=1088) (m:=12) (n:=4)
    prefixTo1100 segment1100To1104

theorem segment1104To1108 :
    stoppedRun 1104 state1104 4 = some state1108 :=
  stoppedBatch%

theorem prefixTo1108 :
    stoppedRun 1088 initial 20 = some state1108 :=
  stoppedRun_join (start:=1088) (m:=16) (n:=4)
    prefixTo1104 segment1104To1108

theorem segment1108To1112 :
    stoppedRun 1108 state1108 4 = some state1112 :=
  stoppedBatch%

theorem prefixTo1112 :
    stoppedRun 1088 initial 24 = some state1112 :=
  stoppedRun_join (start:=1088) (m:=20) (n:=4)
    prefixTo1108 segment1108To1112

theorem segment1112To1116 :
    stoppedRun 1112 state1112 4 = some state1116 :=
  stoppedBatch%

theorem prefixTo1116 :
    stoppedRun 1088 initial 28 = some state1116 :=
  stoppedRun_join (start:=1088) (m:=24) (n:=4)
    prefixTo1112 segment1112To1116

theorem segment1116To1120 :
    stoppedRun 1116 state1116 4 = some state1120 :=
  stoppedBatch%

theorem prefixTo1120 :
    stoppedRun 1088 initial 32 = some state1120 :=
  stoppedRun_join (start:=1088) (m:=28) (n:=4)
    prefixTo1116 segment1116To1120

theorem checked : stoppedRun 1088 initial 32 = some terminal :=
  prefixTo1120

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1088To1120
