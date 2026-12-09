import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1920To1952

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1920 : State := ⟨⟨(packedColumn% "boundary-1920.bin" 0), (packedColumn% "boundary-1920.bin" 1)⟩, ⟨(packedColumn% "boundary-1920.bin" 2), (packedColumn% "boundary-1920.bin" 3)⟩, (packedColumn% "boundary-1920.bin" 4)⟩
def state1924 : State := ⟨⟨(packedColumn% "boundary-1924.bin" 0), (packedColumn% "boundary-1924.bin" 1)⟩, ⟨(packedColumn% "boundary-1924.bin" 2), (packedColumn% "boundary-1924.bin" 3)⟩, (packedColumn% "boundary-1924.bin" 4)⟩
def state1928 : State := ⟨⟨(packedColumn% "boundary-1928.bin" 0), (packedColumn% "boundary-1928.bin" 1)⟩, ⟨(packedColumn% "boundary-1928.bin" 2), (packedColumn% "boundary-1928.bin" 3)⟩, (packedColumn% "boundary-1928.bin" 4)⟩
def state1932 : State := ⟨⟨(packedColumn% "boundary-1932.bin" 0), (packedColumn% "boundary-1932.bin" 1)⟩, ⟨(packedColumn% "boundary-1932.bin" 2), (packedColumn% "boundary-1932.bin" 3)⟩, (packedColumn% "boundary-1932.bin" 4)⟩
def state1936 : State := ⟨⟨(packedColumn% "boundary-1936.bin" 0), (packedColumn% "boundary-1936.bin" 1)⟩, ⟨(packedColumn% "boundary-1936.bin" 2), (packedColumn% "boundary-1936.bin" 3)⟩, (packedColumn% "boundary-1936.bin" 4)⟩
def state1940 : State := ⟨⟨(packedColumn% "boundary-1940.bin" 0), (packedColumn% "boundary-1940.bin" 1)⟩, ⟨(packedColumn% "boundary-1940.bin" 2), (packedColumn% "boundary-1940.bin" 3)⟩, (packedColumn% "boundary-1940.bin" 4)⟩
def state1944 : State := ⟨⟨(packedColumn% "boundary-1944.bin" 0), (packedColumn% "boundary-1944.bin" 1)⟩, ⟨(packedColumn% "boundary-1944.bin" 2), (packedColumn% "boundary-1944.bin" 3)⟩, (packedColumn% "boundary-1944.bin" 4)⟩
def state1948 : State := ⟨⟨(packedColumn% "boundary-1948.bin" 0), (packedColumn% "boundary-1948.bin" 1)⟩, ⟨(packedColumn% "boundary-1948.bin" 2), (packedColumn% "boundary-1948.bin" 3)⟩, (packedColumn% "boundary-1948.bin" 4)⟩
def state1952 : State := ⟨⟨(packedColumn% "boundary-1952.bin" 0), (packedColumn% "boundary-1952.bin" 1)⟩, ⟨(packedColumn% "boundary-1952.bin" 2), (packedColumn% "boundary-1952.bin" 3)⟩, (packedColumn% "boundary-1952.bin" 4)⟩
def initial : State := state1920
def terminal : State := state1952

theorem segment1920To1924 :
    stoppedRun 1920 state1920 4 = some state1924 :=
  stoppedBatch%

theorem prefixTo1924 :
    stoppedRun 1920 initial 4 = some state1924 :=
  segment1920To1924

theorem segment1924To1928 :
    stoppedRun 1924 state1924 4 = some state1928 :=
  stoppedBatch%

theorem prefixTo1928 :
    stoppedRun 1920 initial 8 = some state1928 :=
  stoppedRun_join (start:=1920) (m:=4) (n:=4)
    prefixTo1924 segment1924To1928

theorem segment1928To1932 :
    stoppedRun 1928 state1928 4 = some state1932 :=
  stoppedBatch%

theorem prefixTo1932 :
    stoppedRun 1920 initial 12 = some state1932 :=
  stoppedRun_join (start:=1920) (m:=8) (n:=4)
    prefixTo1928 segment1928To1932

theorem segment1932To1936 :
    stoppedRun 1932 state1932 4 = some state1936 :=
  stoppedBatch%

theorem prefixTo1936 :
    stoppedRun 1920 initial 16 = some state1936 :=
  stoppedRun_join (start:=1920) (m:=12) (n:=4)
    prefixTo1932 segment1932To1936

theorem segment1936To1940 :
    stoppedRun 1936 state1936 4 = some state1940 :=
  stoppedBatch%

theorem prefixTo1940 :
    stoppedRun 1920 initial 20 = some state1940 :=
  stoppedRun_join (start:=1920) (m:=16) (n:=4)
    prefixTo1936 segment1936To1940

theorem segment1940To1944 :
    stoppedRun 1940 state1940 4 = some state1944 :=
  stoppedBatch%

theorem prefixTo1944 :
    stoppedRun 1920 initial 24 = some state1944 :=
  stoppedRun_join (start:=1920) (m:=20) (n:=4)
    prefixTo1940 segment1940To1944

theorem segment1944To1948 :
    stoppedRun 1944 state1944 4 = some state1948 :=
  stoppedBatch%

theorem prefixTo1948 :
    stoppedRun 1920 initial 28 = some state1948 :=
  stoppedRun_join (start:=1920) (m:=24) (n:=4)
    prefixTo1944 segment1944To1948

theorem segment1948To1952 :
    stoppedRun 1948 state1948 4 = some state1952 :=
  stoppedBatch%

theorem prefixTo1952 :
    stoppedRun 1920 initial 32 = some state1952 :=
  stoppedRun_join (start:=1920) (m:=28) (n:=4)
    prefixTo1948 segment1948To1952

theorem checked : stoppedRun 1920 initial 32 = some terminal :=
  prefixTo1952

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1920To1952
