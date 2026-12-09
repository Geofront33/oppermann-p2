import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1024To1056

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1024 : State := ⟨⟨(packedColumn% "boundary-1024.bin" 0), (packedColumn% "boundary-1024.bin" 1)⟩, ⟨(packedColumn% "boundary-1024.bin" 2), (packedColumn% "boundary-1024.bin" 3)⟩, (packedColumn% "boundary-1024.bin" 4)⟩
def state1028 : State := ⟨⟨(packedColumn% "boundary-1028.bin" 0), (packedColumn% "boundary-1028.bin" 1)⟩, ⟨(packedColumn% "boundary-1028.bin" 2), (packedColumn% "boundary-1028.bin" 3)⟩, (packedColumn% "boundary-1028.bin" 4)⟩
def state1032 : State := ⟨⟨(packedColumn% "boundary-1032.bin" 0), (packedColumn% "boundary-1032.bin" 1)⟩, ⟨(packedColumn% "boundary-1032.bin" 2), (packedColumn% "boundary-1032.bin" 3)⟩, (packedColumn% "boundary-1032.bin" 4)⟩
def state1036 : State := ⟨⟨(packedColumn% "boundary-1036.bin" 0), (packedColumn% "boundary-1036.bin" 1)⟩, ⟨(packedColumn% "boundary-1036.bin" 2), (packedColumn% "boundary-1036.bin" 3)⟩, (packedColumn% "boundary-1036.bin" 4)⟩
def state1040 : State := ⟨⟨(packedColumn% "boundary-1040.bin" 0), (packedColumn% "boundary-1040.bin" 1)⟩, ⟨(packedColumn% "boundary-1040.bin" 2), (packedColumn% "boundary-1040.bin" 3)⟩, (packedColumn% "boundary-1040.bin" 4)⟩
def state1044 : State := ⟨⟨(packedColumn% "boundary-1044.bin" 0), (packedColumn% "boundary-1044.bin" 1)⟩, ⟨(packedColumn% "boundary-1044.bin" 2), (packedColumn% "boundary-1044.bin" 3)⟩, (packedColumn% "boundary-1044.bin" 4)⟩
def state1048 : State := ⟨⟨(packedColumn% "boundary-1048.bin" 0), (packedColumn% "boundary-1048.bin" 1)⟩, ⟨(packedColumn% "boundary-1048.bin" 2), (packedColumn% "boundary-1048.bin" 3)⟩, (packedColumn% "boundary-1048.bin" 4)⟩
def state1052 : State := ⟨⟨(packedColumn% "boundary-1052.bin" 0), (packedColumn% "boundary-1052.bin" 1)⟩, ⟨(packedColumn% "boundary-1052.bin" 2), (packedColumn% "boundary-1052.bin" 3)⟩, (packedColumn% "boundary-1052.bin" 4)⟩
def state1056 : State := ⟨⟨(packedColumn% "boundary-1056.bin" 0), (packedColumn% "boundary-1056.bin" 1)⟩, ⟨(packedColumn% "boundary-1056.bin" 2), (packedColumn% "boundary-1056.bin" 3)⟩, (packedColumn% "boundary-1056.bin" 4)⟩
def initial : State := state1024
def terminal : State := state1056

theorem segment1024To1028 :
    stoppedRun 1024 state1024 4 = some state1028 :=
  stoppedBatch%

theorem prefixTo1028 :
    stoppedRun 1024 initial 4 = some state1028 :=
  segment1024To1028

theorem segment1028To1032 :
    stoppedRun 1028 state1028 4 = some state1032 :=
  stoppedBatch%

theorem prefixTo1032 :
    stoppedRun 1024 initial 8 = some state1032 :=
  stoppedRun_join (start:=1024) (m:=4) (n:=4)
    prefixTo1028 segment1028To1032

theorem segment1032To1036 :
    stoppedRun 1032 state1032 4 = some state1036 :=
  stoppedBatch%

theorem prefixTo1036 :
    stoppedRun 1024 initial 12 = some state1036 :=
  stoppedRun_join (start:=1024) (m:=8) (n:=4)
    prefixTo1032 segment1032To1036

theorem segment1036To1040 :
    stoppedRun 1036 state1036 4 = some state1040 :=
  stoppedBatch%

theorem prefixTo1040 :
    stoppedRun 1024 initial 16 = some state1040 :=
  stoppedRun_join (start:=1024) (m:=12) (n:=4)
    prefixTo1036 segment1036To1040

theorem segment1040To1044 :
    stoppedRun 1040 state1040 4 = some state1044 :=
  stoppedBatch%

theorem prefixTo1044 :
    stoppedRun 1024 initial 20 = some state1044 :=
  stoppedRun_join (start:=1024) (m:=16) (n:=4)
    prefixTo1040 segment1040To1044

theorem segment1044To1048 :
    stoppedRun 1044 state1044 4 = some state1048 :=
  stoppedBatch%

theorem prefixTo1048 :
    stoppedRun 1024 initial 24 = some state1048 :=
  stoppedRun_join (start:=1024) (m:=20) (n:=4)
    prefixTo1044 segment1044To1048

theorem segment1048To1052 :
    stoppedRun 1048 state1048 4 = some state1052 :=
  stoppedBatch%

theorem prefixTo1052 :
    stoppedRun 1024 initial 28 = some state1052 :=
  stoppedRun_join (start:=1024) (m:=24) (n:=4)
    prefixTo1048 segment1048To1052

theorem segment1052To1056 :
    stoppedRun 1052 state1052 4 = some state1056 :=
  stoppedBatch%

theorem prefixTo1056 :
    stoppedRun 1024 initial 32 = some state1056 :=
  stoppedRun_join (start:=1024) (m:=28) (n:=4)
    prefixTo1052 segment1052To1056

theorem checked : stoppedRun 1024 initial 32 = some terminal :=
  prefixTo1056

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1024To1056
