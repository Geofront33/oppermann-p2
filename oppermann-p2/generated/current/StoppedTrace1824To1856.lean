import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1824To1856

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1824 : State := ⟨⟨(packedColumn% "boundary-1824.bin" 0), (packedColumn% "boundary-1824.bin" 1)⟩, ⟨(packedColumn% "boundary-1824.bin" 2), (packedColumn% "boundary-1824.bin" 3)⟩, (packedColumn% "boundary-1824.bin" 4)⟩
def state1828 : State := ⟨⟨(packedColumn% "boundary-1828.bin" 0), (packedColumn% "boundary-1828.bin" 1)⟩, ⟨(packedColumn% "boundary-1828.bin" 2), (packedColumn% "boundary-1828.bin" 3)⟩, (packedColumn% "boundary-1828.bin" 4)⟩
def state1832 : State := ⟨⟨(packedColumn% "boundary-1832.bin" 0), (packedColumn% "boundary-1832.bin" 1)⟩, ⟨(packedColumn% "boundary-1832.bin" 2), (packedColumn% "boundary-1832.bin" 3)⟩, (packedColumn% "boundary-1832.bin" 4)⟩
def state1836 : State := ⟨⟨(packedColumn% "boundary-1836.bin" 0), (packedColumn% "boundary-1836.bin" 1)⟩, ⟨(packedColumn% "boundary-1836.bin" 2), (packedColumn% "boundary-1836.bin" 3)⟩, (packedColumn% "boundary-1836.bin" 4)⟩
def state1840 : State := ⟨⟨(packedColumn% "boundary-1840.bin" 0), (packedColumn% "boundary-1840.bin" 1)⟩, ⟨(packedColumn% "boundary-1840.bin" 2), (packedColumn% "boundary-1840.bin" 3)⟩, (packedColumn% "boundary-1840.bin" 4)⟩
def state1844 : State := ⟨⟨(packedColumn% "boundary-1844.bin" 0), (packedColumn% "boundary-1844.bin" 1)⟩, ⟨(packedColumn% "boundary-1844.bin" 2), (packedColumn% "boundary-1844.bin" 3)⟩, (packedColumn% "boundary-1844.bin" 4)⟩
def state1848 : State := ⟨⟨(packedColumn% "boundary-1848.bin" 0), (packedColumn% "boundary-1848.bin" 1)⟩, ⟨(packedColumn% "boundary-1848.bin" 2), (packedColumn% "boundary-1848.bin" 3)⟩, (packedColumn% "boundary-1848.bin" 4)⟩
def state1852 : State := ⟨⟨(packedColumn% "boundary-1852.bin" 0), (packedColumn% "boundary-1852.bin" 1)⟩, ⟨(packedColumn% "boundary-1852.bin" 2), (packedColumn% "boundary-1852.bin" 3)⟩, (packedColumn% "boundary-1852.bin" 4)⟩
def state1856 : State := ⟨⟨(packedColumn% "boundary-1856.bin" 0), (packedColumn% "boundary-1856.bin" 1)⟩, ⟨(packedColumn% "boundary-1856.bin" 2), (packedColumn% "boundary-1856.bin" 3)⟩, (packedColumn% "boundary-1856.bin" 4)⟩
def initial : State := state1824
def terminal : State := state1856

theorem segment1824To1828 :
    stoppedRun 1824 state1824 4 = some state1828 :=
  stoppedBatch%

theorem prefixTo1828 :
    stoppedRun 1824 initial 4 = some state1828 :=
  segment1824To1828

theorem segment1828To1832 :
    stoppedRun 1828 state1828 4 = some state1832 :=
  stoppedBatch%

theorem prefixTo1832 :
    stoppedRun 1824 initial 8 = some state1832 :=
  stoppedRun_join (start:=1824) (m:=4) (n:=4)
    prefixTo1828 segment1828To1832

theorem segment1832To1836 :
    stoppedRun 1832 state1832 4 = some state1836 :=
  stoppedBatch%

theorem prefixTo1836 :
    stoppedRun 1824 initial 12 = some state1836 :=
  stoppedRun_join (start:=1824) (m:=8) (n:=4)
    prefixTo1832 segment1832To1836

theorem segment1836To1840 :
    stoppedRun 1836 state1836 4 = some state1840 :=
  stoppedBatch%

theorem prefixTo1840 :
    stoppedRun 1824 initial 16 = some state1840 :=
  stoppedRun_join (start:=1824) (m:=12) (n:=4)
    prefixTo1836 segment1836To1840

theorem segment1840To1844 :
    stoppedRun 1840 state1840 4 = some state1844 :=
  stoppedBatch%

theorem prefixTo1844 :
    stoppedRun 1824 initial 20 = some state1844 :=
  stoppedRun_join (start:=1824) (m:=16) (n:=4)
    prefixTo1840 segment1840To1844

theorem segment1844To1848 :
    stoppedRun 1844 state1844 4 = some state1848 :=
  stoppedBatch%

theorem prefixTo1848 :
    stoppedRun 1824 initial 24 = some state1848 :=
  stoppedRun_join (start:=1824) (m:=20) (n:=4)
    prefixTo1844 segment1844To1848

theorem segment1848To1852 :
    stoppedRun 1848 state1848 4 = some state1852 :=
  stoppedBatch%

theorem prefixTo1852 :
    stoppedRun 1824 initial 28 = some state1852 :=
  stoppedRun_join (start:=1824) (m:=24) (n:=4)
    prefixTo1848 segment1848To1852

theorem segment1852To1856 :
    stoppedRun 1852 state1852 4 = some state1856 :=
  stoppedBatch%

theorem prefixTo1856 :
    stoppedRun 1824 initial 32 = some state1856 :=
  stoppedRun_join (start:=1824) (m:=28) (n:=4)
    prefixTo1852 segment1852To1856

theorem checked : stoppedRun 1824 initial 32 = some terminal :=
  prefixTo1856

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1824To1856
