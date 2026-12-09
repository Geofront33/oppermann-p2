import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1568To1600

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1568 : State := ⟨⟨(packedColumn% "boundary-1568.bin" 0), (packedColumn% "boundary-1568.bin" 1)⟩, ⟨(packedColumn% "boundary-1568.bin" 2), (packedColumn% "boundary-1568.bin" 3)⟩, (packedColumn% "boundary-1568.bin" 4)⟩
def state1572 : State := ⟨⟨(packedColumn% "boundary-1572.bin" 0), (packedColumn% "boundary-1572.bin" 1)⟩, ⟨(packedColumn% "boundary-1572.bin" 2), (packedColumn% "boundary-1572.bin" 3)⟩, (packedColumn% "boundary-1572.bin" 4)⟩
def state1576 : State := ⟨⟨(packedColumn% "boundary-1576.bin" 0), (packedColumn% "boundary-1576.bin" 1)⟩, ⟨(packedColumn% "boundary-1576.bin" 2), (packedColumn% "boundary-1576.bin" 3)⟩, (packedColumn% "boundary-1576.bin" 4)⟩
def state1580 : State := ⟨⟨(packedColumn% "boundary-1580.bin" 0), (packedColumn% "boundary-1580.bin" 1)⟩, ⟨(packedColumn% "boundary-1580.bin" 2), (packedColumn% "boundary-1580.bin" 3)⟩, (packedColumn% "boundary-1580.bin" 4)⟩
def state1584 : State := ⟨⟨(packedColumn% "boundary-1584.bin" 0), (packedColumn% "boundary-1584.bin" 1)⟩, ⟨(packedColumn% "boundary-1584.bin" 2), (packedColumn% "boundary-1584.bin" 3)⟩, (packedColumn% "boundary-1584.bin" 4)⟩
def state1588 : State := ⟨⟨(packedColumn% "boundary-1588.bin" 0), (packedColumn% "boundary-1588.bin" 1)⟩, ⟨(packedColumn% "boundary-1588.bin" 2), (packedColumn% "boundary-1588.bin" 3)⟩, (packedColumn% "boundary-1588.bin" 4)⟩
def state1592 : State := ⟨⟨(packedColumn% "boundary-1592.bin" 0), (packedColumn% "boundary-1592.bin" 1)⟩, ⟨(packedColumn% "boundary-1592.bin" 2), (packedColumn% "boundary-1592.bin" 3)⟩, (packedColumn% "boundary-1592.bin" 4)⟩
def state1596 : State := ⟨⟨(packedColumn% "boundary-1596.bin" 0), (packedColumn% "boundary-1596.bin" 1)⟩, ⟨(packedColumn% "boundary-1596.bin" 2), (packedColumn% "boundary-1596.bin" 3)⟩, (packedColumn% "boundary-1596.bin" 4)⟩
def state1600 : State := ⟨⟨(packedColumn% "boundary-1600.bin" 0), (packedColumn% "boundary-1600.bin" 1)⟩, ⟨(packedColumn% "boundary-1600.bin" 2), (packedColumn% "boundary-1600.bin" 3)⟩, (packedColumn% "boundary-1600.bin" 4)⟩
def initial : State := state1568
def terminal : State := state1600

theorem segment1568To1572 :
    stoppedRun 1568 state1568 4 = some state1572 :=
  stoppedBatch%

theorem prefixTo1572 :
    stoppedRun 1568 initial 4 = some state1572 :=
  segment1568To1572

theorem segment1572To1576 :
    stoppedRun 1572 state1572 4 = some state1576 :=
  stoppedBatch%

theorem prefixTo1576 :
    stoppedRun 1568 initial 8 = some state1576 :=
  stoppedRun_join (start:=1568) (m:=4) (n:=4)
    prefixTo1572 segment1572To1576

theorem segment1576To1580 :
    stoppedRun 1576 state1576 4 = some state1580 :=
  stoppedBatch%

theorem prefixTo1580 :
    stoppedRun 1568 initial 12 = some state1580 :=
  stoppedRun_join (start:=1568) (m:=8) (n:=4)
    prefixTo1576 segment1576To1580

theorem segment1580To1584 :
    stoppedRun 1580 state1580 4 = some state1584 :=
  stoppedBatch%

theorem prefixTo1584 :
    stoppedRun 1568 initial 16 = some state1584 :=
  stoppedRun_join (start:=1568) (m:=12) (n:=4)
    prefixTo1580 segment1580To1584

theorem segment1584To1588 :
    stoppedRun 1584 state1584 4 = some state1588 :=
  stoppedBatch%

theorem prefixTo1588 :
    stoppedRun 1568 initial 20 = some state1588 :=
  stoppedRun_join (start:=1568) (m:=16) (n:=4)
    prefixTo1584 segment1584To1588

theorem segment1588To1592 :
    stoppedRun 1588 state1588 4 = some state1592 :=
  stoppedBatch%

theorem prefixTo1592 :
    stoppedRun 1568 initial 24 = some state1592 :=
  stoppedRun_join (start:=1568) (m:=20) (n:=4)
    prefixTo1588 segment1588To1592

theorem segment1592To1596 :
    stoppedRun 1592 state1592 4 = some state1596 :=
  stoppedBatch%

theorem prefixTo1596 :
    stoppedRun 1568 initial 28 = some state1596 :=
  stoppedRun_join (start:=1568) (m:=24) (n:=4)
    prefixTo1592 segment1592To1596

theorem segment1596To1600 :
    stoppedRun 1596 state1596 4 = some state1600 :=
  stoppedBatch%

theorem prefixTo1600 :
    stoppedRun 1568 initial 32 = some state1600 :=
  stoppedRun_join (start:=1568) (m:=28) (n:=4)
    prefixTo1596 segment1596To1600

theorem checked : stoppedRun 1568 initial 32 = some terminal :=
  prefixTo1600

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1568To1600
