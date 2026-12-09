import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1888To1920

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1888 : State := ⟨⟨(packedColumn% "boundary-1888.bin" 0), (packedColumn% "boundary-1888.bin" 1)⟩, ⟨(packedColumn% "boundary-1888.bin" 2), (packedColumn% "boundary-1888.bin" 3)⟩, (packedColumn% "boundary-1888.bin" 4)⟩
def state1892 : State := ⟨⟨(packedColumn% "boundary-1892.bin" 0), (packedColumn% "boundary-1892.bin" 1)⟩, ⟨(packedColumn% "boundary-1892.bin" 2), (packedColumn% "boundary-1892.bin" 3)⟩, (packedColumn% "boundary-1892.bin" 4)⟩
def state1896 : State := ⟨⟨(packedColumn% "boundary-1896.bin" 0), (packedColumn% "boundary-1896.bin" 1)⟩, ⟨(packedColumn% "boundary-1896.bin" 2), (packedColumn% "boundary-1896.bin" 3)⟩, (packedColumn% "boundary-1896.bin" 4)⟩
def state1900 : State := ⟨⟨(packedColumn% "boundary-1900.bin" 0), (packedColumn% "boundary-1900.bin" 1)⟩, ⟨(packedColumn% "boundary-1900.bin" 2), (packedColumn% "boundary-1900.bin" 3)⟩, (packedColumn% "boundary-1900.bin" 4)⟩
def state1904 : State := ⟨⟨(packedColumn% "boundary-1904.bin" 0), (packedColumn% "boundary-1904.bin" 1)⟩, ⟨(packedColumn% "boundary-1904.bin" 2), (packedColumn% "boundary-1904.bin" 3)⟩, (packedColumn% "boundary-1904.bin" 4)⟩
def state1908 : State := ⟨⟨(packedColumn% "boundary-1908.bin" 0), (packedColumn% "boundary-1908.bin" 1)⟩, ⟨(packedColumn% "boundary-1908.bin" 2), (packedColumn% "boundary-1908.bin" 3)⟩, (packedColumn% "boundary-1908.bin" 4)⟩
def state1912 : State := ⟨⟨(packedColumn% "boundary-1912.bin" 0), (packedColumn% "boundary-1912.bin" 1)⟩, ⟨(packedColumn% "boundary-1912.bin" 2), (packedColumn% "boundary-1912.bin" 3)⟩, (packedColumn% "boundary-1912.bin" 4)⟩
def state1916 : State := ⟨⟨(packedColumn% "boundary-1916.bin" 0), (packedColumn% "boundary-1916.bin" 1)⟩, ⟨(packedColumn% "boundary-1916.bin" 2), (packedColumn% "boundary-1916.bin" 3)⟩, (packedColumn% "boundary-1916.bin" 4)⟩
def state1920 : State := ⟨⟨(packedColumn% "boundary-1920.bin" 0), (packedColumn% "boundary-1920.bin" 1)⟩, ⟨(packedColumn% "boundary-1920.bin" 2), (packedColumn% "boundary-1920.bin" 3)⟩, (packedColumn% "boundary-1920.bin" 4)⟩
def initial : State := state1888
def terminal : State := state1920

theorem segment1888To1892 :
    stoppedRun 1888 state1888 4 = some state1892 :=
  stoppedBatch%

theorem prefixTo1892 :
    stoppedRun 1888 initial 4 = some state1892 :=
  segment1888To1892

theorem segment1892To1896 :
    stoppedRun 1892 state1892 4 = some state1896 :=
  stoppedBatch%

theorem prefixTo1896 :
    stoppedRun 1888 initial 8 = some state1896 :=
  stoppedRun_join (start:=1888) (m:=4) (n:=4)
    prefixTo1892 segment1892To1896

theorem segment1896To1900 :
    stoppedRun 1896 state1896 4 = some state1900 :=
  stoppedBatch%

theorem prefixTo1900 :
    stoppedRun 1888 initial 12 = some state1900 :=
  stoppedRun_join (start:=1888) (m:=8) (n:=4)
    prefixTo1896 segment1896To1900

theorem segment1900To1904 :
    stoppedRun 1900 state1900 4 = some state1904 :=
  stoppedBatch%

theorem prefixTo1904 :
    stoppedRun 1888 initial 16 = some state1904 :=
  stoppedRun_join (start:=1888) (m:=12) (n:=4)
    prefixTo1900 segment1900To1904

theorem segment1904To1908 :
    stoppedRun 1904 state1904 4 = some state1908 :=
  stoppedBatch%

theorem prefixTo1908 :
    stoppedRun 1888 initial 20 = some state1908 :=
  stoppedRun_join (start:=1888) (m:=16) (n:=4)
    prefixTo1904 segment1904To1908

theorem segment1908To1912 :
    stoppedRun 1908 state1908 4 = some state1912 :=
  stoppedBatch%

theorem prefixTo1912 :
    stoppedRun 1888 initial 24 = some state1912 :=
  stoppedRun_join (start:=1888) (m:=20) (n:=4)
    prefixTo1908 segment1908To1912

theorem segment1912To1916 :
    stoppedRun 1912 state1912 4 = some state1916 :=
  stoppedBatch%

theorem prefixTo1916 :
    stoppedRun 1888 initial 28 = some state1916 :=
  stoppedRun_join (start:=1888) (m:=24) (n:=4)
    prefixTo1912 segment1912To1916

theorem segment1916To1920 :
    stoppedRun 1916 state1916 4 = some state1920 :=
  stoppedBatch%

theorem prefixTo1920 :
    stoppedRun 1888 initial 32 = some state1920 :=
  stoppedRun_join (start:=1888) (m:=28) (n:=4)
    prefixTo1916 segment1916To1920

theorem checked : stoppedRun 1888 initial 32 = some terminal :=
  prefixTo1920

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1888To1920
