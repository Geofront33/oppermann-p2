import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1536To1568

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1536 : State := ⟨⟨(packedColumn% "boundary-1536.bin" 0), (packedColumn% "boundary-1536.bin" 1)⟩, ⟨(packedColumn% "boundary-1536.bin" 2), (packedColumn% "boundary-1536.bin" 3)⟩, (packedColumn% "boundary-1536.bin" 4)⟩
def state1540 : State := ⟨⟨(packedColumn% "boundary-1540.bin" 0), (packedColumn% "boundary-1540.bin" 1)⟩, ⟨(packedColumn% "boundary-1540.bin" 2), (packedColumn% "boundary-1540.bin" 3)⟩, (packedColumn% "boundary-1540.bin" 4)⟩
def state1544 : State := ⟨⟨(packedColumn% "boundary-1544.bin" 0), (packedColumn% "boundary-1544.bin" 1)⟩, ⟨(packedColumn% "boundary-1544.bin" 2), (packedColumn% "boundary-1544.bin" 3)⟩, (packedColumn% "boundary-1544.bin" 4)⟩
def state1548 : State := ⟨⟨(packedColumn% "boundary-1548.bin" 0), (packedColumn% "boundary-1548.bin" 1)⟩, ⟨(packedColumn% "boundary-1548.bin" 2), (packedColumn% "boundary-1548.bin" 3)⟩, (packedColumn% "boundary-1548.bin" 4)⟩
def state1552 : State := ⟨⟨(packedColumn% "boundary-1552.bin" 0), (packedColumn% "boundary-1552.bin" 1)⟩, ⟨(packedColumn% "boundary-1552.bin" 2), (packedColumn% "boundary-1552.bin" 3)⟩, (packedColumn% "boundary-1552.bin" 4)⟩
def state1556 : State := ⟨⟨(packedColumn% "boundary-1556.bin" 0), (packedColumn% "boundary-1556.bin" 1)⟩, ⟨(packedColumn% "boundary-1556.bin" 2), (packedColumn% "boundary-1556.bin" 3)⟩, (packedColumn% "boundary-1556.bin" 4)⟩
def state1560 : State := ⟨⟨(packedColumn% "boundary-1560.bin" 0), (packedColumn% "boundary-1560.bin" 1)⟩, ⟨(packedColumn% "boundary-1560.bin" 2), (packedColumn% "boundary-1560.bin" 3)⟩, (packedColumn% "boundary-1560.bin" 4)⟩
def state1564 : State := ⟨⟨(packedColumn% "boundary-1564.bin" 0), (packedColumn% "boundary-1564.bin" 1)⟩, ⟨(packedColumn% "boundary-1564.bin" 2), (packedColumn% "boundary-1564.bin" 3)⟩, (packedColumn% "boundary-1564.bin" 4)⟩
def state1568 : State := ⟨⟨(packedColumn% "boundary-1568.bin" 0), (packedColumn% "boundary-1568.bin" 1)⟩, ⟨(packedColumn% "boundary-1568.bin" 2), (packedColumn% "boundary-1568.bin" 3)⟩, (packedColumn% "boundary-1568.bin" 4)⟩
def initial : State := state1536
def terminal : State := state1568

theorem segment1536To1540 :
    stoppedRun 1536 state1536 4 = some state1540 :=
  stoppedBatch%

theorem prefixTo1540 :
    stoppedRun 1536 initial 4 = some state1540 :=
  segment1536To1540

theorem segment1540To1544 :
    stoppedRun 1540 state1540 4 = some state1544 :=
  stoppedBatch%

theorem prefixTo1544 :
    stoppedRun 1536 initial 8 = some state1544 :=
  stoppedRun_join (start:=1536) (m:=4) (n:=4)
    prefixTo1540 segment1540To1544

theorem segment1544To1548 :
    stoppedRun 1544 state1544 4 = some state1548 :=
  stoppedBatch%

theorem prefixTo1548 :
    stoppedRun 1536 initial 12 = some state1548 :=
  stoppedRun_join (start:=1536) (m:=8) (n:=4)
    prefixTo1544 segment1544To1548

theorem segment1548To1552 :
    stoppedRun 1548 state1548 4 = some state1552 :=
  stoppedBatch%

theorem prefixTo1552 :
    stoppedRun 1536 initial 16 = some state1552 :=
  stoppedRun_join (start:=1536) (m:=12) (n:=4)
    prefixTo1548 segment1548To1552

theorem segment1552To1556 :
    stoppedRun 1552 state1552 4 = some state1556 :=
  stoppedBatch%

theorem prefixTo1556 :
    stoppedRun 1536 initial 20 = some state1556 :=
  stoppedRun_join (start:=1536) (m:=16) (n:=4)
    prefixTo1552 segment1552To1556

theorem segment1556To1560 :
    stoppedRun 1556 state1556 4 = some state1560 :=
  stoppedBatch%

theorem prefixTo1560 :
    stoppedRun 1536 initial 24 = some state1560 :=
  stoppedRun_join (start:=1536) (m:=20) (n:=4)
    prefixTo1556 segment1556To1560

theorem segment1560To1564 :
    stoppedRun 1560 state1560 4 = some state1564 :=
  stoppedBatch%

theorem prefixTo1564 :
    stoppedRun 1536 initial 28 = some state1564 :=
  stoppedRun_join (start:=1536) (m:=24) (n:=4)
    prefixTo1560 segment1560To1564

theorem segment1564To1568 :
    stoppedRun 1564 state1564 4 = some state1568 :=
  stoppedBatch%

theorem prefixTo1568 :
    stoppedRun 1536 initial 32 = some state1568 :=
  stoppedRun_join (start:=1536) (m:=28) (n:=4)
    prefixTo1564 segment1564To1568

theorem checked : stoppedRun 1536 initial 32 = some terminal :=
  prefixTo1568

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1536To1568
