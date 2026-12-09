import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace0To32

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state0 : State := ⟨⟨(packedColumn% "boundary-0000.bin" 0), (packedColumn% "boundary-0000.bin" 1)⟩, ⟨(packedColumn% "boundary-0000.bin" 2), (packedColumn% "boundary-0000.bin" 3)⟩, 0⟩
def state4 : State := ⟨⟨(packedColumn% "boundary-0004.bin" 0), (packedColumn% "boundary-0004.bin" 1)⟩, ⟨(packedColumn% "boundary-0004.bin" 2), (packedColumn% "boundary-0004.bin" 3)⟩, (packedColumn% "boundary-0004.bin" 4)⟩
def state8 : State := ⟨⟨(packedColumn% "boundary-0008.bin" 0), (packedColumn% "boundary-0008.bin" 1)⟩, ⟨(packedColumn% "boundary-0008.bin" 2), (packedColumn% "boundary-0008.bin" 3)⟩, (packedColumn% "boundary-0008.bin" 4)⟩
def state12 : State := ⟨⟨(packedColumn% "boundary-0012.bin" 0), (packedColumn% "boundary-0012.bin" 1)⟩, ⟨(packedColumn% "boundary-0012.bin" 2), (packedColumn% "boundary-0012.bin" 3)⟩, (packedColumn% "boundary-0012.bin" 4)⟩
def state16 : State := ⟨⟨(packedColumn% "boundary-0016.bin" 0), (packedColumn% "boundary-0016.bin" 1)⟩, ⟨(packedColumn% "boundary-0016.bin" 2), (packedColumn% "boundary-0016.bin" 3)⟩, (packedColumn% "boundary-0016.bin" 4)⟩
def state20 : State := ⟨⟨(packedColumn% "boundary-0020.bin" 0), (packedColumn% "boundary-0020.bin" 1)⟩, ⟨(packedColumn% "boundary-0020.bin" 2), (packedColumn% "boundary-0020.bin" 3)⟩, (packedColumn% "boundary-0020.bin" 4)⟩
def state24 : State := ⟨⟨(packedColumn% "boundary-0024.bin" 0), (packedColumn% "boundary-0024.bin" 1)⟩, ⟨(packedColumn% "boundary-0024.bin" 2), (packedColumn% "boundary-0024.bin" 3)⟩, (packedColumn% "boundary-0024.bin" 4)⟩
def state28 : State := ⟨⟨(packedColumn% "boundary-0028.bin" 0), (packedColumn% "boundary-0028.bin" 1)⟩, ⟨(packedColumn% "boundary-0028.bin" 2), (packedColumn% "boundary-0028.bin" 3)⟩, (packedColumn% "boundary-0028.bin" 4)⟩
def state32 : State := ⟨⟨(packedColumn% "boundary-0032.bin" 0), (packedColumn% "boundary-0032.bin" 1)⟩, ⟨(packedColumn% "boundary-0032.bin" 2), (packedColumn% "boundary-0032.bin" 3)⟩, (packedColumn% "boundary-0032.bin" 4)⟩
def initial : State := state0
def terminal : State := state32

theorem seedChecked : seedState initial.hard = some initial :=
  packedCheck% "initial stopped state"

#print axioms seedChecked

theorem segment0To4 :
    stoppedRun 0 state0 4 = some state4 :=
  stoppedBatch%

theorem prefixTo4 :
    stoppedRun 0 initial 4 = some state4 :=
  segment0To4

theorem segment4To8 :
    stoppedRun 4 state4 4 = some state8 :=
  stoppedBatch%

theorem prefixTo8 :
    stoppedRun 0 initial 8 = some state8 :=
  stoppedRun_join (start:=0) (m:=4) (n:=4)
    prefixTo4 segment4To8

theorem segment8To12 :
    stoppedRun 8 state8 4 = some state12 :=
  stoppedBatch%

theorem prefixTo12 :
    stoppedRun 0 initial 12 = some state12 :=
  stoppedRun_join (start:=0) (m:=8) (n:=4)
    prefixTo8 segment8To12

theorem segment12To16 :
    stoppedRun 12 state12 4 = some state16 :=
  stoppedBatch%

theorem prefixTo16 :
    stoppedRun 0 initial 16 = some state16 :=
  stoppedRun_join (start:=0) (m:=12) (n:=4)
    prefixTo12 segment12To16

theorem segment16To20 :
    stoppedRun 16 state16 4 = some state20 :=
  stoppedBatch%

theorem prefixTo20 :
    stoppedRun 0 initial 20 = some state20 :=
  stoppedRun_join (start:=0) (m:=16) (n:=4)
    prefixTo16 segment16To20

theorem segment20To24 :
    stoppedRun 20 state20 4 = some state24 :=
  stoppedBatch%

theorem prefixTo24 :
    stoppedRun 0 initial 24 = some state24 :=
  stoppedRun_join (start:=0) (m:=20) (n:=4)
    prefixTo20 segment20To24

theorem segment24To28 :
    stoppedRun 24 state24 4 = some state28 :=
  stoppedBatch%

theorem prefixTo28 :
    stoppedRun 0 initial 28 = some state28 :=
  stoppedRun_join (start:=0) (m:=24) (n:=4)
    prefixTo24 segment24To28

theorem segment28To32 :
    stoppedRun 28 state28 4 = some state32 :=
  stoppedBatch%

theorem prefixTo32 :
    stoppedRun 0 initial 32 = some state32 :=
  stoppedRun_join (start:=0) (m:=28) (n:=4)
    prefixTo28 segment28To32

theorem checked : stoppedRun 0 initial 32 = some terminal :=
  prefixTo32

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace0To32
