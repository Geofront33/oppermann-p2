import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1632To1664

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1632 : State := ⟨⟨(packedColumn% "boundary-1632.bin" 0), (packedColumn% "boundary-1632.bin" 1)⟩, ⟨(packedColumn% "boundary-1632.bin" 2), (packedColumn% "boundary-1632.bin" 3)⟩, (packedColumn% "boundary-1632.bin" 4)⟩
def state1636 : State := ⟨⟨(packedColumn% "boundary-1636.bin" 0), (packedColumn% "boundary-1636.bin" 1)⟩, ⟨(packedColumn% "boundary-1636.bin" 2), (packedColumn% "boundary-1636.bin" 3)⟩, (packedColumn% "boundary-1636.bin" 4)⟩
def state1640 : State := ⟨⟨(packedColumn% "boundary-1640.bin" 0), (packedColumn% "boundary-1640.bin" 1)⟩, ⟨(packedColumn% "boundary-1640.bin" 2), (packedColumn% "boundary-1640.bin" 3)⟩, (packedColumn% "boundary-1640.bin" 4)⟩
def state1644 : State := ⟨⟨(packedColumn% "boundary-1644.bin" 0), (packedColumn% "boundary-1644.bin" 1)⟩, ⟨(packedColumn% "boundary-1644.bin" 2), (packedColumn% "boundary-1644.bin" 3)⟩, (packedColumn% "boundary-1644.bin" 4)⟩
def state1648 : State := ⟨⟨(packedColumn% "boundary-1648.bin" 0), (packedColumn% "boundary-1648.bin" 1)⟩, ⟨(packedColumn% "boundary-1648.bin" 2), (packedColumn% "boundary-1648.bin" 3)⟩, (packedColumn% "boundary-1648.bin" 4)⟩
def state1652 : State := ⟨⟨(packedColumn% "boundary-1652.bin" 0), (packedColumn% "boundary-1652.bin" 1)⟩, ⟨(packedColumn% "boundary-1652.bin" 2), (packedColumn% "boundary-1652.bin" 3)⟩, (packedColumn% "boundary-1652.bin" 4)⟩
def state1656 : State := ⟨⟨(packedColumn% "boundary-1656.bin" 0), (packedColumn% "boundary-1656.bin" 1)⟩, ⟨(packedColumn% "boundary-1656.bin" 2), (packedColumn% "boundary-1656.bin" 3)⟩, (packedColumn% "boundary-1656.bin" 4)⟩
def state1660 : State := ⟨⟨(packedColumn% "boundary-1660.bin" 0), (packedColumn% "boundary-1660.bin" 1)⟩, ⟨(packedColumn% "boundary-1660.bin" 2), (packedColumn% "boundary-1660.bin" 3)⟩, (packedColumn% "boundary-1660.bin" 4)⟩
def state1664 : State := ⟨⟨(packedColumn% "boundary-1664.bin" 0), (packedColumn% "boundary-1664.bin" 1)⟩, ⟨(packedColumn% "boundary-1664.bin" 2), (packedColumn% "boundary-1664.bin" 3)⟩, (packedColumn% "boundary-1664.bin" 4)⟩
def initial : State := state1632
def terminal : State := state1664

theorem segment1632To1636 :
    stoppedRun 1632 state1632 4 = some state1636 :=
  stoppedBatch%

theorem prefixTo1636 :
    stoppedRun 1632 initial 4 = some state1636 :=
  segment1632To1636

theorem segment1636To1640 :
    stoppedRun 1636 state1636 4 = some state1640 :=
  stoppedBatch%

theorem prefixTo1640 :
    stoppedRun 1632 initial 8 = some state1640 :=
  stoppedRun_join (start:=1632) (m:=4) (n:=4)
    prefixTo1636 segment1636To1640

theorem segment1640To1644 :
    stoppedRun 1640 state1640 4 = some state1644 :=
  stoppedBatch%

theorem prefixTo1644 :
    stoppedRun 1632 initial 12 = some state1644 :=
  stoppedRun_join (start:=1632) (m:=8) (n:=4)
    prefixTo1640 segment1640To1644

theorem segment1644To1648 :
    stoppedRun 1644 state1644 4 = some state1648 :=
  stoppedBatch%

theorem prefixTo1648 :
    stoppedRun 1632 initial 16 = some state1648 :=
  stoppedRun_join (start:=1632) (m:=12) (n:=4)
    prefixTo1644 segment1644To1648

theorem segment1648To1652 :
    stoppedRun 1648 state1648 4 = some state1652 :=
  stoppedBatch%

theorem prefixTo1652 :
    stoppedRun 1632 initial 20 = some state1652 :=
  stoppedRun_join (start:=1632) (m:=16) (n:=4)
    prefixTo1648 segment1648To1652

theorem segment1652To1656 :
    stoppedRun 1652 state1652 4 = some state1656 :=
  stoppedBatch%

theorem prefixTo1656 :
    stoppedRun 1632 initial 24 = some state1656 :=
  stoppedRun_join (start:=1632) (m:=20) (n:=4)
    prefixTo1652 segment1652To1656

theorem segment1656To1660 :
    stoppedRun 1656 state1656 4 = some state1660 :=
  stoppedBatch%

theorem prefixTo1660 :
    stoppedRun 1632 initial 28 = some state1660 :=
  stoppedRun_join (start:=1632) (m:=24) (n:=4)
    prefixTo1656 segment1656To1660

theorem segment1660To1664 :
    stoppedRun 1660 state1660 4 = some state1664 :=
  stoppedBatch%

theorem prefixTo1664 :
    stoppedRun 1632 initial 32 = some state1664 :=
  stoppedRun_join (start:=1632) (m:=28) (n:=4)
    prefixTo1660 segment1660To1664

theorem checked : stoppedRun 1632 initial 32 = some terminal :=
  prefixTo1664

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1632To1664
