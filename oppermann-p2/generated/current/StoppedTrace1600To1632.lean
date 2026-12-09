import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1600To1632

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1600 : State := ⟨⟨(packedColumn% "boundary-1600.bin" 0), (packedColumn% "boundary-1600.bin" 1)⟩, ⟨(packedColumn% "boundary-1600.bin" 2), (packedColumn% "boundary-1600.bin" 3)⟩, (packedColumn% "boundary-1600.bin" 4)⟩
def state1604 : State := ⟨⟨(packedColumn% "boundary-1604.bin" 0), (packedColumn% "boundary-1604.bin" 1)⟩, ⟨(packedColumn% "boundary-1604.bin" 2), (packedColumn% "boundary-1604.bin" 3)⟩, (packedColumn% "boundary-1604.bin" 4)⟩
def state1608 : State := ⟨⟨(packedColumn% "boundary-1608.bin" 0), (packedColumn% "boundary-1608.bin" 1)⟩, ⟨(packedColumn% "boundary-1608.bin" 2), (packedColumn% "boundary-1608.bin" 3)⟩, (packedColumn% "boundary-1608.bin" 4)⟩
def state1612 : State := ⟨⟨(packedColumn% "boundary-1612.bin" 0), (packedColumn% "boundary-1612.bin" 1)⟩, ⟨(packedColumn% "boundary-1612.bin" 2), (packedColumn% "boundary-1612.bin" 3)⟩, (packedColumn% "boundary-1612.bin" 4)⟩
def state1616 : State := ⟨⟨(packedColumn% "boundary-1616.bin" 0), (packedColumn% "boundary-1616.bin" 1)⟩, ⟨(packedColumn% "boundary-1616.bin" 2), (packedColumn% "boundary-1616.bin" 3)⟩, (packedColumn% "boundary-1616.bin" 4)⟩
def state1620 : State := ⟨⟨(packedColumn% "boundary-1620.bin" 0), (packedColumn% "boundary-1620.bin" 1)⟩, ⟨(packedColumn% "boundary-1620.bin" 2), (packedColumn% "boundary-1620.bin" 3)⟩, (packedColumn% "boundary-1620.bin" 4)⟩
def state1624 : State := ⟨⟨(packedColumn% "boundary-1624.bin" 0), (packedColumn% "boundary-1624.bin" 1)⟩, ⟨(packedColumn% "boundary-1624.bin" 2), (packedColumn% "boundary-1624.bin" 3)⟩, (packedColumn% "boundary-1624.bin" 4)⟩
def state1628 : State := ⟨⟨(packedColumn% "boundary-1628.bin" 0), (packedColumn% "boundary-1628.bin" 1)⟩, ⟨(packedColumn% "boundary-1628.bin" 2), (packedColumn% "boundary-1628.bin" 3)⟩, (packedColumn% "boundary-1628.bin" 4)⟩
def state1632 : State := ⟨⟨(packedColumn% "boundary-1632.bin" 0), (packedColumn% "boundary-1632.bin" 1)⟩, ⟨(packedColumn% "boundary-1632.bin" 2), (packedColumn% "boundary-1632.bin" 3)⟩, (packedColumn% "boundary-1632.bin" 4)⟩
def initial : State := state1600
def terminal : State := state1632

theorem segment1600To1604 :
    stoppedRun 1600 state1600 4 = some state1604 :=
  stoppedBatch%

theorem prefixTo1604 :
    stoppedRun 1600 initial 4 = some state1604 :=
  segment1600To1604

theorem segment1604To1608 :
    stoppedRun 1604 state1604 4 = some state1608 :=
  stoppedBatch%

theorem prefixTo1608 :
    stoppedRun 1600 initial 8 = some state1608 :=
  stoppedRun_join (start:=1600) (m:=4) (n:=4)
    prefixTo1604 segment1604To1608

theorem segment1608To1612 :
    stoppedRun 1608 state1608 4 = some state1612 :=
  stoppedBatch%

theorem prefixTo1612 :
    stoppedRun 1600 initial 12 = some state1612 :=
  stoppedRun_join (start:=1600) (m:=8) (n:=4)
    prefixTo1608 segment1608To1612

theorem segment1612To1616 :
    stoppedRun 1612 state1612 4 = some state1616 :=
  stoppedBatch%

theorem prefixTo1616 :
    stoppedRun 1600 initial 16 = some state1616 :=
  stoppedRun_join (start:=1600) (m:=12) (n:=4)
    prefixTo1612 segment1612To1616

theorem segment1616To1620 :
    stoppedRun 1616 state1616 4 = some state1620 :=
  stoppedBatch%

theorem prefixTo1620 :
    stoppedRun 1600 initial 20 = some state1620 :=
  stoppedRun_join (start:=1600) (m:=16) (n:=4)
    prefixTo1616 segment1616To1620

theorem segment1620To1624 :
    stoppedRun 1620 state1620 4 = some state1624 :=
  stoppedBatch%

theorem prefixTo1624 :
    stoppedRun 1600 initial 24 = some state1624 :=
  stoppedRun_join (start:=1600) (m:=20) (n:=4)
    prefixTo1620 segment1620To1624

theorem segment1624To1628 :
    stoppedRun 1624 state1624 4 = some state1628 :=
  stoppedBatch%

theorem prefixTo1628 :
    stoppedRun 1600 initial 28 = some state1628 :=
  stoppedRun_join (start:=1600) (m:=24) (n:=4)
    prefixTo1624 segment1624To1628

theorem segment1628To1632 :
    stoppedRun 1628 state1628 4 = some state1632 :=
  stoppedBatch%

theorem prefixTo1632 :
    stoppedRun 1600 initial 32 = some state1632 :=
  stoppedRun_join (start:=1600) (m:=28) (n:=4)
    prefixTo1628 segment1628To1632

theorem checked : stoppedRun 1600 initial 32 = some terminal :=
  prefixTo1632

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1600To1632
