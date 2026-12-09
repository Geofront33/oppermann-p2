import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1664To1696

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1664 : State := ⟨⟨(packedColumn% "boundary-1664.bin" 0), (packedColumn% "boundary-1664.bin" 1)⟩, ⟨(packedColumn% "boundary-1664.bin" 2), (packedColumn% "boundary-1664.bin" 3)⟩, (packedColumn% "boundary-1664.bin" 4)⟩
def state1668 : State := ⟨⟨(packedColumn% "boundary-1668.bin" 0), (packedColumn% "boundary-1668.bin" 1)⟩, ⟨(packedColumn% "boundary-1668.bin" 2), (packedColumn% "boundary-1668.bin" 3)⟩, (packedColumn% "boundary-1668.bin" 4)⟩
def state1672 : State := ⟨⟨(packedColumn% "boundary-1672.bin" 0), (packedColumn% "boundary-1672.bin" 1)⟩, ⟨(packedColumn% "boundary-1672.bin" 2), (packedColumn% "boundary-1672.bin" 3)⟩, (packedColumn% "boundary-1672.bin" 4)⟩
def state1676 : State := ⟨⟨(packedColumn% "boundary-1676.bin" 0), (packedColumn% "boundary-1676.bin" 1)⟩, ⟨(packedColumn% "boundary-1676.bin" 2), (packedColumn% "boundary-1676.bin" 3)⟩, (packedColumn% "boundary-1676.bin" 4)⟩
def state1680 : State := ⟨⟨(packedColumn% "boundary-1680.bin" 0), (packedColumn% "boundary-1680.bin" 1)⟩, ⟨(packedColumn% "boundary-1680.bin" 2), (packedColumn% "boundary-1680.bin" 3)⟩, (packedColumn% "boundary-1680.bin" 4)⟩
def state1684 : State := ⟨⟨(packedColumn% "boundary-1684.bin" 0), (packedColumn% "boundary-1684.bin" 1)⟩, ⟨(packedColumn% "boundary-1684.bin" 2), (packedColumn% "boundary-1684.bin" 3)⟩, (packedColumn% "boundary-1684.bin" 4)⟩
def state1688 : State := ⟨⟨(packedColumn% "boundary-1688.bin" 0), (packedColumn% "boundary-1688.bin" 1)⟩, ⟨(packedColumn% "boundary-1688.bin" 2), (packedColumn% "boundary-1688.bin" 3)⟩, (packedColumn% "boundary-1688.bin" 4)⟩
def state1692 : State := ⟨⟨(packedColumn% "boundary-1692.bin" 0), (packedColumn% "boundary-1692.bin" 1)⟩, ⟨(packedColumn% "boundary-1692.bin" 2), (packedColumn% "boundary-1692.bin" 3)⟩, (packedColumn% "boundary-1692.bin" 4)⟩
def state1696 : State := ⟨⟨(packedColumn% "boundary-1696.bin" 0), (packedColumn% "boundary-1696.bin" 1)⟩, ⟨(packedColumn% "boundary-1696.bin" 2), (packedColumn% "boundary-1696.bin" 3)⟩, (packedColumn% "boundary-1696.bin" 4)⟩
def initial : State := state1664
def terminal : State := state1696

theorem segment1664To1668 :
    stoppedRun 1664 state1664 4 = some state1668 :=
  stoppedBatch%

theorem prefixTo1668 :
    stoppedRun 1664 initial 4 = some state1668 :=
  segment1664To1668

theorem segment1668To1672 :
    stoppedRun 1668 state1668 4 = some state1672 :=
  stoppedBatch%

theorem prefixTo1672 :
    stoppedRun 1664 initial 8 = some state1672 :=
  stoppedRun_join (start:=1664) (m:=4) (n:=4)
    prefixTo1668 segment1668To1672

theorem segment1672To1676 :
    stoppedRun 1672 state1672 4 = some state1676 :=
  stoppedBatch%

theorem prefixTo1676 :
    stoppedRun 1664 initial 12 = some state1676 :=
  stoppedRun_join (start:=1664) (m:=8) (n:=4)
    prefixTo1672 segment1672To1676

theorem segment1676To1680 :
    stoppedRun 1676 state1676 4 = some state1680 :=
  stoppedBatch%

theorem prefixTo1680 :
    stoppedRun 1664 initial 16 = some state1680 :=
  stoppedRun_join (start:=1664) (m:=12) (n:=4)
    prefixTo1676 segment1676To1680

theorem segment1680To1684 :
    stoppedRun 1680 state1680 4 = some state1684 :=
  stoppedBatch%

theorem prefixTo1684 :
    stoppedRun 1664 initial 20 = some state1684 :=
  stoppedRun_join (start:=1664) (m:=16) (n:=4)
    prefixTo1680 segment1680To1684

theorem segment1684To1688 :
    stoppedRun 1684 state1684 4 = some state1688 :=
  stoppedBatch%

theorem prefixTo1688 :
    stoppedRun 1664 initial 24 = some state1688 :=
  stoppedRun_join (start:=1664) (m:=20) (n:=4)
    prefixTo1684 segment1684To1688

theorem segment1688To1692 :
    stoppedRun 1688 state1688 4 = some state1692 :=
  stoppedBatch%

theorem prefixTo1692 :
    stoppedRun 1664 initial 28 = some state1692 :=
  stoppedRun_join (start:=1664) (m:=24) (n:=4)
    prefixTo1688 segment1688To1692

theorem segment1692To1696 :
    stoppedRun 1692 state1692 4 = some state1696 :=
  stoppedBatch%

theorem prefixTo1696 :
    stoppedRun 1664 initial 32 = some state1696 :=
  stoppedRun_join (start:=1664) (m:=28) (n:=4)
    prefixTo1692 segment1692To1696

theorem checked : stoppedRun 1664 initial 32 = some terminal :=
  prefixTo1696

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1664To1696
