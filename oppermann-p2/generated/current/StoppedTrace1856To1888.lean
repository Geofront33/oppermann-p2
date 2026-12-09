import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1856To1888

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1856 : State := ⟨⟨(packedColumn% "boundary-1856.bin" 0), (packedColumn% "boundary-1856.bin" 1)⟩, ⟨(packedColumn% "boundary-1856.bin" 2), (packedColumn% "boundary-1856.bin" 3)⟩, (packedColumn% "boundary-1856.bin" 4)⟩
def state1860 : State := ⟨⟨(packedColumn% "boundary-1860.bin" 0), (packedColumn% "boundary-1860.bin" 1)⟩, ⟨(packedColumn% "boundary-1860.bin" 2), (packedColumn% "boundary-1860.bin" 3)⟩, (packedColumn% "boundary-1860.bin" 4)⟩
def state1864 : State := ⟨⟨(packedColumn% "boundary-1864.bin" 0), (packedColumn% "boundary-1864.bin" 1)⟩, ⟨(packedColumn% "boundary-1864.bin" 2), (packedColumn% "boundary-1864.bin" 3)⟩, (packedColumn% "boundary-1864.bin" 4)⟩
def state1868 : State := ⟨⟨(packedColumn% "boundary-1868.bin" 0), (packedColumn% "boundary-1868.bin" 1)⟩, ⟨(packedColumn% "boundary-1868.bin" 2), (packedColumn% "boundary-1868.bin" 3)⟩, (packedColumn% "boundary-1868.bin" 4)⟩
def state1872 : State := ⟨⟨(packedColumn% "boundary-1872.bin" 0), (packedColumn% "boundary-1872.bin" 1)⟩, ⟨(packedColumn% "boundary-1872.bin" 2), (packedColumn% "boundary-1872.bin" 3)⟩, (packedColumn% "boundary-1872.bin" 4)⟩
def state1876 : State := ⟨⟨(packedColumn% "boundary-1876.bin" 0), (packedColumn% "boundary-1876.bin" 1)⟩, ⟨(packedColumn% "boundary-1876.bin" 2), (packedColumn% "boundary-1876.bin" 3)⟩, (packedColumn% "boundary-1876.bin" 4)⟩
def state1880 : State := ⟨⟨(packedColumn% "boundary-1880.bin" 0), (packedColumn% "boundary-1880.bin" 1)⟩, ⟨(packedColumn% "boundary-1880.bin" 2), (packedColumn% "boundary-1880.bin" 3)⟩, (packedColumn% "boundary-1880.bin" 4)⟩
def state1884 : State := ⟨⟨(packedColumn% "boundary-1884.bin" 0), (packedColumn% "boundary-1884.bin" 1)⟩, ⟨(packedColumn% "boundary-1884.bin" 2), (packedColumn% "boundary-1884.bin" 3)⟩, (packedColumn% "boundary-1884.bin" 4)⟩
def state1888 : State := ⟨⟨(packedColumn% "boundary-1888.bin" 0), (packedColumn% "boundary-1888.bin" 1)⟩, ⟨(packedColumn% "boundary-1888.bin" 2), (packedColumn% "boundary-1888.bin" 3)⟩, (packedColumn% "boundary-1888.bin" 4)⟩
def initial : State := state1856
def terminal : State := state1888

theorem segment1856To1860 :
    stoppedRun 1856 state1856 4 = some state1860 :=
  stoppedBatch%

theorem prefixTo1860 :
    stoppedRun 1856 initial 4 = some state1860 :=
  segment1856To1860

theorem segment1860To1864 :
    stoppedRun 1860 state1860 4 = some state1864 :=
  stoppedBatch%

theorem prefixTo1864 :
    stoppedRun 1856 initial 8 = some state1864 :=
  stoppedRun_join (start:=1856) (m:=4) (n:=4)
    prefixTo1860 segment1860To1864

theorem segment1864To1868 :
    stoppedRun 1864 state1864 4 = some state1868 :=
  stoppedBatch%

theorem prefixTo1868 :
    stoppedRun 1856 initial 12 = some state1868 :=
  stoppedRun_join (start:=1856) (m:=8) (n:=4)
    prefixTo1864 segment1864To1868

theorem segment1868To1872 :
    stoppedRun 1868 state1868 4 = some state1872 :=
  stoppedBatch%

theorem prefixTo1872 :
    stoppedRun 1856 initial 16 = some state1872 :=
  stoppedRun_join (start:=1856) (m:=12) (n:=4)
    prefixTo1868 segment1868To1872

theorem segment1872To1876 :
    stoppedRun 1872 state1872 4 = some state1876 :=
  stoppedBatch%

theorem prefixTo1876 :
    stoppedRun 1856 initial 20 = some state1876 :=
  stoppedRun_join (start:=1856) (m:=16) (n:=4)
    prefixTo1872 segment1872To1876

theorem segment1876To1880 :
    stoppedRun 1876 state1876 4 = some state1880 :=
  stoppedBatch%

theorem prefixTo1880 :
    stoppedRun 1856 initial 24 = some state1880 :=
  stoppedRun_join (start:=1856) (m:=20) (n:=4)
    prefixTo1876 segment1876To1880

theorem segment1880To1884 :
    stoppedRun 1880 state1880 4 = some state1884 :=
  stoppedBatch%

theorem prefixTo1884 :
    stoppedRun 1856 initial 28 = some state1884 :=
  stoppedRun_join (start:=1856) (m:=24) (n:=4)
    prefixTo1880 segment1880To1884

theorem segment1884To1888 :
    stoppedRun 1884 state1884 4 = some state1888 :=
  stoppedBatch%

theorem prefixTo1888 :
    stoppedRun 1856 initial 32 = some state1888 :=
  stoppedRun_join (start:=1856) (m:=28) (n:=4)
    prefixTo1884 segment1884To1888

theorem checked : stoppedRun 1856 initial 32 = some terminal :=
  prefixTo1888

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1856To1888
