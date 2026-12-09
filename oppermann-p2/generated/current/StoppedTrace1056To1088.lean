import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1056To1088

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1056 : State := ⟨⟨(packedColumn% "boundary-1056.bin" 0), (packedColumn% "boundary-1056.bin" 1)⟩, ⟨(packedColumn% "boundary-1056.bin" 2), (packedColumn% "boundary-1056.bin" 3)⟩, (packedColumn% "boundary-1056.bin" 4)⟩
def state1060 : State := ⟨⟨(packedColumn% "boundary-1060.bin" 0), (packedColumn% "boundary-1060.bin" 1)⟩, ⟨(packedColumn% "boundary-1060.bin" 2), (packedColumn% "boundary-1060.bin" 3)⟩, (packedColumn% "boundary-1060.bin" 4)⟩
def state1064 : State := ⟨⟨(packedColumn% "boundary-1064.bin" 0), (packedColumn% "boundary-1064.bin" 1)⟩, ⟨(packedColumn% "boundary-1064.bin" 2), (packedColumn% "boundary-1064.bin" 3)⟩, (packedColumn% "boundary-1064.bin" 4)⟩
def state1068 : State := ⟨⟨(packedColumn% "boundary-1068.bin" 0), (packedColumn% "boundary-1068.bin" 1)⟩, ⟨(packedColumn% "boundary-1068.bin" 2), (packedColumn% "boundary-1068.bin" 3)⟩, (packedColumn% "boundary-1068.bin" 4)⟩
def state1072 : State := ⟨⟨(packedColumn% "boundary-1072.bin" 0), (packedColumn% "boundary-1072.bin" 1)⟩, ⟨(packedColumn% "boundary-1072.bin" 2), (packedColumn% "boundary-1072.bin" 3)⟩, (packedColumn% "boundary-1072.bin" 4)⟩
def state1076 : State := ⟨⟨(packedColumn% "boundary-1076.bin" 0), (packedColumn% "boundary-1076.bin" 1)⟩, ⟨(packedColumn% "boundary-1076.bin" 2), (packedColumn% "boundary-1076.bin" 3)⟩, (packedColumn% "boundary-1076.bin" 4)⟩
def state1080 : State := ⟨⟨(packedColumn% "boundary-1080.bin" 0), (packedColumn% "boundary-1080.bin" 1)⟩, ⟨(packedColumn% "boundary-1080.bin" 2), (packedColumn% "boundary-1080.bin" 3)⟩, (packedColumn% "boundary-1080.bin" 4)⟩
def state1084 : State := ⟨⟨(packedColumn% "boundary-1084.bin" 0), (packedColumn% "boundary-1084.bin" 1)⟩, ⟨(packedColumn% "boundary-1084.bin" 2), (packedColumn% "boundary-1084.bin" 3)⟩, (packedColumn% "boundary-1084.bin" 4)⟩
def state1088 : State := ⟨⟨(packedColumn% "boundary-1088.bin" 0), (packedColumn% "boundary-1088.bin" 1)⟩, ⟨(packedColumn% "boundary-1088.bin" 2), (packedColumn% "boundary-1088.bin" 3)⟩, (packedColumn% "boundary-1088.bin" 4)⟩
def initial : State := state1056
def terminal : State := state1088

theorem segment1056To1060 :
    stoppedRun 1056 state1056 4 = some state1060 :=
  stoppedBatch%

theorem prefixTo1060 :
    stoppedRun 1056 initial 4 = some state1060 :=
  segment1056To1060

theorem segment1060To1064 :
    stoppedRun 1060 state1060 4 = some state1064 :=
  stoppedBatch%

theorem prefixTo1064 :
    stoppedRun 1056 initial 8 = some state1064 :=
  stoppedRun_join (start:=1056) (m:=4) (n:=4)
    prefixTo1060 segment1060To1064

theorem segment1064To1068 :
    stoppedRun 1064 state1064 4 = some state1068 :=
  stoppedBatch%

theorem prefixTo1068 :
    stoppedRun 1056 initial 12 = some state1068 :=
  stoppedRun_join (start:=1056) (m:=8) (n:=4)
    prefixTo1064 segment1064To1068

theorem segment1068To1072 :
    stoppedRun 1068 state1068 4 = some state1072 :=
  stoppedBatch%

theorem prefixTo1072 :
    stoppedRun 1056 initial 16 = some state1072 :=
  stoppedRun_join (start:=1056) (m:=12) (n:=4)
    prefixTo1068 segment1068To1072

theorem segment1072To1076 :
    stoppedRun 1072 state1072 4 = some state1076 :=
  stoppedBatch%

theorem prefixTo1076 :
    stoppedRun 1056 initial 20 = some state1076 :=
  stoppedRun_join (start:=1056) (m:=16) (n:=4)
    prefixTo1072 segment1072To1076

theorem segment1076To1080 :
    stoppedRun 1076 state1076 4 = some state1080 :=
  stoppedBatch%

theorem prefixTo1080 :
    stoppedRun 1056 initial 24 = some state1080 :=
  stoppedRun_join (start:=1056) (m:=20) (n:=4)
    prefixTo1076 segment1076To1080

theorem segment1080To1084 :
    stoppedRun 1080 state1080 4 = some state1084 :=
  stoppedBatch%

theorem prefixTo1084 :
    stoppedRun 1056 initial 28 = some state1084 :=
  stoppedRun_join (start:=1056) (m:=24) (n:=4)
    prefixTo1080 segment1080To1084

theorem segment1084To1088 :
    stoppedRun 1084 state1084 4 = some state1088 :=
  stoppedBatch%

theorem prefixTo1088 :
    stoppedRun 1056 initial 32 = some state1088 :=
  stoppedRun_join (start:=1056) (m:=28) (n:=4)
    prefixTo1084 segment1084To1088

theorem checked : stoppedRun 1056 initial 32 = some terminal :=
  prefixTo1088

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1056To1088
