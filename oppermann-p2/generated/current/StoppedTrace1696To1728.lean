import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1696To1728

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1696 : State := ⟨⟨(packedColumn% "boundary-1696.bin" 0), (packedColumn% "boundary-1696.bin" 1)⟩, ⟨(packedColumn% "boundary-1696.bin" 2), (packedColumn% "boundary-1696.bin" 3)⟩, (packedColumn% "boundary-1696.bin" 4)⟩
def state1700 : State := ⟨⟨(packedColumn% "boundary-1700.bin" 0), (packedColumn% "boundary-1700.bin" 1)⟩, ⟨(packedColumn% "boundary-1700.bin" 2), (packedColumn% "boundary-1700.bin" 3)⟩, (packedColumn% "boundary-1700.bin" 4)⟩
def state1704 : State := ⟨⟨(packedColumn% "boundary-1704.bin" 0), (packedColumn% "boundary-1704.bin" 1)⟩, ⟨(packedColumn% "boundary-1704.bin" 2), (packedColumn% "boundary-1704.bin" 3)⟩, (packedColumn% "boundary-1704.bin" 4)⟩
def state1708 : State := ⟨⟨(packedColumn% "boundary-1708.bin" 0), (packedColumn% "boundary-1708.bin" 1)⟩, ⟨(packedColumn% "boundary-1708.bin" 2), (packedColumn% "boundary-1708.bin" 3)⟩, (packedColumn% "boundary-1708.bin" 4)⟩
def state1712 : State := ⟨⟨(packedColumn% "boundary-1712.bin" 0), (packedColumn% "boundary-1712.bin" 1)⟩, ⟨(packedColumn% "boundary-1712.bin" 2), (packedColumn% "boundary-1712.bin" 3)⟩, (packedColumn% "boundary-1712.bin" 4)⟩
def state1716 : State := ⟨⟨(packedColumn% "boundary-1716.bin" 0), (packedColumn% "boundary-1716.bin" 1)⟩, ⟨(packedColumn% "boundary-1716.bin" 2), (packedColumn% "boundary-1716.bin" 3)⟩, (packedColumn% "boundary-1716.bin" 4)⟩
def state1720 : State := ⟨⟨(packedColumn% "boundary-1720.bin" 0), (packedColumn% "boundary-1720.bin" 1)⟩, ⟨(packedColumn% "boundary-1720.bin" 2), (packedColumn% "boundary-1720.bin" 3)⟩, (packedColumn% "boundary-1720.bin" 4)⟩
def state1724 : State := ⟨⟨(packedColumn% "boundary-1724.bin" 0), (packedColumn% "boundary-1724.bin" 1)⟩, ⟨(packedColumn% "boundary-1724.bin" 2), (packedColumn% "boundary-1724.bin" 3)⟩, (packedColumn% "boundary-1724.bin" 4)⟩
def state1728 : State := ⟨⟨(packedColumn% "boundary-1728.bin" 0), (packedColumn% "boundary-1728.bin" 1)⟩, ⟨(packedColumn% "boundary-1728.bin" 2), (packedColumn% "boundary-1728.bin" 3)⟩, (packedColumn% "boundary-1728.bin" 4)⟩
def initial : State := state1696
def terminal : State := state1728

theorem segment1696To1700 :
    stoppedRun 1696 state1696 4 = some state1700 :=
  stoppedBatch%

theorem prefixTo1700 :
    stoppedRun 1696 initial 4 = some state1700 :=
  segment1696To1700

theorem segment1700To1704 :
    stoppedRun 1700 state1700 4 = some state1704 :=
  stoppedBatch%

theorem prefixTo1704 :
    stoppedRun 1696 initial 8 = some state1704 :=
  stoppedRun_join (start:=1696) (m:=4) (n:=4)
    prefixTo1700 segment1700To1704

theorem segment1704To1708 :
    stoppedRun 1704 state1704 4 = some state1708 :=
  stoppedBatch%

theorem prefixTo1708 :
    stoppedRun 1696 initial 12 = some state1708 :=
  stoppedRun_join (start:=1696) (m:=8) (n:=4)
    prefixTo1704 segment1704To1708

theorem segment1708To1712 :
    stoppedRun 1708 state1708 4 = some state1712 :=
  stoppedBatch%

theorem prefixTo1712 :
    stoppedRun 1696 initial 16 = some state1712 :=
  stoppedRun_join (start:=1696) (m:=12) (n:=4)
    prefixTo1708 segment1708To1712

theorem segment1712To1716 :
    stoppedRun 1712 state1712 4 = some state1716 :=
  stoppedBatch%

theorem prefixTo1716 :
    stoppedRun 1696 initial 20 = some state1716 :=
  stoppedRun_join (start:=1696) (m:=16) (n:=4)
    prefixTo1712 segment1712To1716

theorem segment1716To1720 :
    stoppedRun 1716 state1716 4 = some state1720 :=
  stoppedBatch%

theorem prefixTo1720 :
    stoppedRun 1696 initial 24 = some state1720 :=
  stoppedRun_join (start:=1696) (m:=20) (n:=4)
    prefixTo1716 segment1716To1720

theorem segment1720To1724 :
    stoppedRun 1720 state1720 4 = some state1724 :=
  stoppedBatch%

theorem prefixTo1724 :
    stoppedRun 1696 initial 28 = some state1724 :=
  stoppedRun_join (start:=1696) (m:=24) (n:=4)
    prefixTo1720 segment1720To1724

theorem segment1724To1728 :
    stoppedRun 1724 state1724 4 = some state1728 :=
  stoppedBatch%

theorem prefixTo1728 :
    stoppedRun 1696 initial 32 = some state1728 :=
  stoppedRun_join (start:=1696) (m:=28) (n:=4)
    prefixTo1724 segment1724To1728

theorem checked : stoppedRun 1696 initial 32 = some terminal :=
  prefixTo1728

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1696To1728
