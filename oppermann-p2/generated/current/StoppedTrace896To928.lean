import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace896To928

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state896 : State := ⟨⟨(packedColumn% "boundary-0896.bin" 0), (packedColumn% "boundary-0896.bin" 1)⟩, ⟨(packedColumn% "boundary-0896.bin" 2), (packedColumn% "boundary-0896.bin" 3)⟩, (packedColumn% "boundary-0896.bin" 4)⟩
def state900 : State := ⟨⟨(packedColumn% "boundary-0900.bin" 0), (packedColumn% "boundary-0900.bin" 1)⟩, ⟨(packedColumn% "boundary-0900.bin" 2), (packedColumn% "boundary-0900.bin" 3)⟩, (packedColumn% "boundary-0900.bin" 4)⟩
def state904 : State := ⟨⟨(packedColumn% "boundary-0904.bin" 0), (packedColumn% "boundary-0904.bin" 1)⟩, ⟨(packedColumn% "boundary-0904.bin" 2), (packedColumn% "boundary-0904.bin" 3)⟩, (packedColumn% "boundary-0904.bin" 4)⟩
def state908 : State := ⟨⟨(packedColumn% "boundary-0908.bin" 0), (packedColumn% "boundary-0908.bin" 1)⟩, ⟨(packedColumn% "boundary-0908.bin" 2), (packedColumn% "boundary-0908.bin" 3)⟩, (packedColumn% "boundary-0908.bin" 4)⟩
def state912 : State := ⟨⟨(packedColumn% "boundary-0912.bin" 0), (packedColumn% "boundary-0912.bin" 1)⟩, ⟨(packedColumn% "boundary-0912.bin" 2), (packedColumn% "boundary-0912.bin" 3)⟩, (packedColumn% "boundary-0912.bin" 4)⟩
def state916 : State := ⟨⟨(packedColumn% "boundary-0916.bin" 0), (packedColumn% "boundary-0916.bin" 1)⟩, ⟨(packedColumn% "boundary-0916.bin" 2), (packedColumn% "boundary-0916.bin" 3)⟩, (packedColumn% "boundary-0916.bin" 4)⟩
def state920 : State := ⟨⟨(packedColumn% "boundary-0920.bin" 0), (packedColumn% "boundary-0920.bin" 1)⟩, ⟨(packedColumn% "boundary-0920.bin" 2), (packedColumn% "boundary-0920.bin" 3)⟩, (packedColumn% "boundary-0920.bin" 4)⟩
def state924 : State := ⟨⟨(packedColumn% "boundary-0924.bin" 0), (packedColumn% "boundary-0924.bin" 1)⟩, ⟨(packedColumn% "boundary-0924.bin" 2), (packedColumn% "boundary-0924.bin" 3)⟩, (packedColumn% "boundary-0924.bin" 4)⟩
def state928 : State := ⟨⟨(packedColumn% "boundary-0928.bin" 0), (packedColumn% "boundary-0928.bin" 1)⟩, ⟨(packedColumn% "boundary-0928.bin" 2), (packedColumn% "boundary-0928.bin" 3)⟩, (packedColumn% "boundary-0928.bin" 4)⟩
def initial : State := state896
def terminal : State := state928

theorem segment896To900 :
    stoppedRun 896 state896 4 = some state900 :=
  stoppedBatch%

theorem prefixTo900 :
    stoppedRun 896 initial 4 = some state900 :=
  segment896To900

theorem segment900To904 :
    stoppedRun 900 state900 4 = some state904 :=
  stoppedBatch%

theorem prefixTo904 :
    stoppedRun 896 initial 8 = some state904 :=
  stoppedRun_join (start:=896) (m:=4) (n:=4)
    prefixTo900 segment900To904

theorem segment904To908 :
    stoppedRun 904 state904 4 = some state908 :=
  stoppedBatch%

theorem prefixTo908 :
    stoppedRun 896 initial 12 = some state908 :=
  stoppedRun_join (start:=896) (m:=8) (n:=4)
    prefixTo904 segment904To908

theorem segment908To912 :
    stoppedRun 908 state908 4 = some state912 :=
  stoppedBatch%

theorem prefixTo912 :
    stoppedRun 896 initial 16 = some state912 :=
  stoppedRun_join (start:=896) (m:=12) (n:=4)
    prefixTo908 segment908To912

theorem segment912To916 :
    stoppedRun 912 state912 4 = some state916 :=
  stoppedBatch%

theorem prefixTo916 :
    stoppedRun 896 initial 20 = some state916 :=
  stoppedRun_join (start:=896) (m:=16) (n:=4)
    prefixTo912 segment912To916

theorem segment916To920 :
    stoppedRun 916 state916 4 = some state920 :=
  stoppedBatch%

theorem prefixTo920 :
    stoppedRun 896 initial 24 = some state920 :=
  stoppedRun_join (start:=896) (m:=20) (n:=4)
    prefixTo916 segment916To920

theorem segment920To924 :
    stoppedRun 920 state920 4 = some state924 :=
  stoppedBatch%

theorem prefixTo924 :
    stoppedRun 896 initial 28 = some state924 :=
  stoppedRun_join (start:=896) (m:=24) (n:=4)
    prefixTo920 segment920To924

theorem segment924To928 :
    stoppedRun 924 state924 4 = some state928 :=
  stoppedBatch%

theorem prefixTo928 :
    stoppedRun 896 initial 32 = some state928 :=
  stoppedRun_join (start:=896) (m:=28) (n:=4)
    prefixTo924 segment924To928

theorem checked : stoppedRun 896 initial 32 = some terminal :=
  prefixTo928

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace896To928
