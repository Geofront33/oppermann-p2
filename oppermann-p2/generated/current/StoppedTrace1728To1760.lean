import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1728To1760

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1728 : State := ⟨⟨(packedColumn% "boundary-1728.bin" 0), (packedColumn% "boundary-1728.bin" 1)⟩, ⟨(packedColumn% "boundary-1728.bin" 2), (packedColumn% "boundary-1728.bin" 3)⟩, (packedColumn% "boundary-1728.bin" 4)⟩
def state1732 : State := ⟨⟨(packedColumn% "boundary-1732.bin" 0), (packedColumn% "boundary-1732.bin" 1)⟩, ⟨(packedColumn% "boundary-1732.bin" 2), (packedColumn% "boundary-1732.bin" 3)⟩, (packedColumn% "boundary-1732.bin" 4)⟩
def state1736 : State := ⟨⟨(packedColumn% "boundary-1736.bin" 0), (packedColumn% "boundary-1736.bin" 1)⟩, ⟨(packedColumn% "boundary-1736.bin" 2), (packedColumn% "boundary-1736.bin" 3)⟩, (packedColumn% "boundary-1736.bin" 4)⟩
def state1740 : State := ⟨⟨(packedColumn% "boundary-1740.bin" 0), (packedColumn% "boundary-1740.bin" 1)⟩, ⟨(packedColumn% "boundary-1740.bin" 2), (packedColumn% "boundary-1740.bin" 3)⟩, (packedColumn% "boundary-1740.bin" 4)⟩
def state1744 : State := ⟨⟨(packedColumn% "boundary-1744.bin" 0), (packedColumn% "boundary-1744.bin" 1)⟩, ⟨(packedColumn% "boundary-1744.bin" 2), (packedColumn% "boundary-1744.bin" 3)⟩, (packedColumn% "boundary-1744.bin" 4)⟩
def state1748 : State := ⟨⟨(packedColumn% "boundary-1748.bin" 0), (packedColumn% "boundary-1748.bin" 1)⟩, ⟨(packedColumn% "boundary-1748.bin" 2), (packedColumn% "boundary-1748.bin" 3)⟩, (packedColumn% "boundary-1748.bin" 4)⟩
def state1752 : State := ⟨⟨(packedColumn% "boundary-1752.bin" 0), (packedColumn% "boundary-1752.bin" 1)⟩, ⟨(packedColumn% "boundary-1752.bin" 2), (packedColumn% "boundary-1752.bin" 3)⟩, (packedColumn% "boundary-1752.bin" 4)⟩
def state1756 : State := ⟨⟨(packedColumn% "boundary-1756.bin" 0), (packedColumn% "boundary-1756.bin" 1)⟩, ⟨(packedColumn% "boundary-1756.bin" 2), (packedColumn% "boundary-1756.bin" 3)⟩, (packedColumn% "boundary-1756.bin" 4)⟩
def state1760 : State := ⟨⟨(packedColumn% "boundary-1760.bin" 0), (packedColumn% "boundary-1760.bin" 1)⟩, ⟨(packedColumn% "boundary-1760.bin" 2), (packedColumn% "boundary-1760.bin" 3)⟩, (packedColumn% "boundary-1760.bin" 4)⟩
def initial : State := state1728
def terminal : State := state1760

theorem segment1728To1732 :
    stoppedRun 1728 state1728 4 = some state1732 :=
  stoppedBatch%

theorem prefixTo1732 :
    stoppedRun 1728 initial 4 = some state1732 :=
  segment1728To1732

theorem segment1732To1736 :
    stoppedRun 1732 state1732 4 = some state1736 :=
  stoppedBatch%

theorem prefixTo1736 :
    stoppedRun 1728 initial 8 = some state1736 :=
  stoppedRun_join (start:=1728) (m:=4) (n:=4)
    prefixTo1732 segment1732To1736

theorem segment1736To1740 :
    stoppedRun 1736 state1736 4 = some state1740 :=
  stoppedBatch%

theorem prefixTo1740 :
    stoppedRun 1728 initial 12 = some state1740 :=
  stoppedRun_join (start:=1728) (m:=8) (n:=4)
    prefixTo1736 segment1736To1740

theorem segment1740To1744 :
    stoppedRun 1740 state1740 4 = some state1744 :=
  stoppedBatch%

theorem prefixTo1744 :
    stoppedRun 1728 initial 16 = some state1744 :=
  stoppedRun_join (start:=1728) (m:=12) (n:=4)
    prefixTo1740 segment1740To1744

theorem segment1744To1748 :
    stoppedRun 1744 state1744 4 = some state1748 :=
  stoppedBatch%

theorem prefixTo1748 :
    stoppedRun 1728 initial 20 = some state1748 :=
  stoppedRun_join (start:=1728) (m:=16) (n:=4)
    prefixTo1744 segment1744To1748

theorem segment1748To1752 :
    stoppedRun 1748 state1748 4 = some state1752 :=
  stoppedBatch%

theorem prefixTo1752 :
    stoppedRun 1728 initial 24 = some state1752 :=
  stoppedRun_join (start:=1728) (m:=20) (n:=4)
    prefixTo1748 segment1748To1752

theorem segment1752To1756 :
    stoppedRun 1752 state1752 4 = some state1756 :=
  stoppedBatch%

theorem prefixTo1756 :
    stoppedRun 1728 initial 28 = some state1756 :=
  stoppedRun_join (start:=1728) (m:=24) (n:=4)
    prefixTo1752 segment1752To1756

theorem segment1756To1760 :
    stoppedRun 1756 state1756 4 = some state1760 :=
  stoppedBatch%

theorem prefixTo1760 :
    stoppedRun 1728 initial 32 = some state1760 :=
  stoppedRun_join (start:=1728) (m:=28) (n:=4)
    prefixTo1756 segment1756To1760

theorem checked : stoppedRun 1728 initial 32 = some terminal :=
  prefixTo1760

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1728To1760
