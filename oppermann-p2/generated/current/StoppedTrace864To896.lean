import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace864To896

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state864 : State := ⟨⟨(packedColumn% "boundary-0864.bin" 0), (packedColumn% "boundary-0864.bin" 1)⟩, ⟨(packedColumn% "boundary-0864.bin" 2), (packedColumn% "boundary-0864.bin" 3)⟩, (packedColumn% "boundary-0864.bin" 4)⟩
def state868 : State := ⟨⟨(packedColumn% "boundary-0868.bin" 0), (packedColumn% "boundary-0868.bin" 1)⟩, ⟨(packedColumn% "boundary-0868.bin" 2), (packedColumn% "boundary-0868.bin" 3)⟩, (packedColumn% "boundary-0868.bin" 4)⟩
def state872 : State := ⟨⟨(packedColumn% "boundary-0872.bin" 0), (packedColumn% "boundary-0872.bin" 1)⟩, ⟨(packedColumn% "boundary-0872.bin" 2), (packedColumn% "boundary-0872.bin" 3)⟩, (packedColumn% "boundary-0872.bin" 4)⟩
def state876 : State := ⟨⟨(packedColumn% "boundary-0876.bin" 0), (packedColumn% "boundary-0876.bin" 1)⟩, ⟨(packedColumn% "boundary-0876.bin" 2), (packedColumn% "boundary-0876.bin" 3)⟩, (packedColumn% "boundary-0876.bin" 4)⟩
def state880 : State := ⟨⟨(packedColumn% "boundary-0880.bin" 0), (packedColumn% "boundary-0880.bin" 1)⟩, ⟨(packedColumn% "boundary-0880.bin" 2), (packedColumn% "boundary-0880.bin" 3)⟩, (packedColumn% "boundary-0880.bin" 4)⟩
def state884 : State := ⟨⟨(packedColumn% "boundary-0884.bin" 0), (packedColumn% "boundary-0884.bin" 1)⟩, ⟨(packedColumn% "boundary-0884.bin" 2), (packedColumn% "boundary-0884.bin" 3)⟩, (packedColumn% "boundary-0884.bin" 4)⟩
def state888 : State := ⟨⟨(packedColumn% "boundary-0888.bin" 0), (packedColumn% "boundary-0888.bin" 1)⟩, ⟨(packedColumn% "boundary-0888.bin" 2), (packedColumn% "boundary-0888.bin" 3)⟩, (packedColumn% "boundary-0888.bin" 4)⟩
def state892 : State := ⟨⟨(packedColumn% "boundary-0892.bin" 0), (packedColumn% "boundary-0892.bin" 1)⟩, ⟨(packedColumn% "boundary-0892.bin" 2), (packedColumn% "boundary-0892.bin" 3)⟩, (packedColumn% "boundary-0892.bin" 4)⟩
def state896 : State := ⟨⟨(packedColumn% "boundary-0896.bin" 0), (packedColumn% "boundary-0896.bin" 1)⟩, ⟨(packedColumn% "boundary-0896.bin" 2), (packedColumn% "boundary-0896.bin" 3)⟩, (packedColumn% "boundary-0896.bin" 4)⟩
def initial : State := state864
def terminal : State := state896

theorem segment864To868 :
    stoppedRun 864 state864 4 = some state868 :=
  stoppedBatch%

theorem prefixTo868 :
    stoppedRun 864 initial 4 = some state868 :=
  segment864To868

theorem segment868To872 :
    stoppedRun 868 state868 4 = some state872 :=
  stoppedBatch%

theorem prefixTo872 :
    stoppedRun 864 initial 8 = some state872 :=
  stoppedRun_join (start:=864) (m:=4) (n:=4)
    prefixTo868 segment868To872

theorem segment872To876 :
    stoppedRun 872 state872 4 = some state876 :=
  stoppedBatch%

theorem prefixTo876 :
    stoppedRun 864 initial 12 = some state876 :=
  stoppedRun_join (start:=864) (m:=8) (n:=4)
    prefixTo872 segment872To876

theorem segment876To880 :
    stoppedRun 876 state876 4 = some state880 :=
  stoppedBatch%

theorem prefixTo880 :
    stoppedRun 864 initial 16 = some state880 :=
  stoppedRun_join (start:=864) (m:=12) (n:=4)
    prefixTo876 segment876To880

theorem segment880To884 :
    stoppedRun 880 state880 4 = some state884 :=
  stoppedBatch%

theorem prefixTo884 :
    stoppedRun 864 initial 20 = some state884 :=
  stoppedRun_join (start:=864) (m:=16) (n:=4)
    prefixTo880 segment880To884

theorem segment884To888 :
    stoppedRun 884 state884 4 = some state888 :=
  stoppedBatch%

theorem prefixTo888 :
    stoppedRun 864 initial 24 = some state888 :=
  stoppedRun_join (start:=864) (m:=20) (n:=4)
    prefixTo884 segment884To888

theorem segment888To892 :
    stoppedRun 888 state888 4 = some state892 :=
  stoppedBatch%

theorem prefixTo892 :
    stoppedRun 864 initial 28 = some state892 :=
  stoppedRun_join (start:=864) (m:=24) (n:=4)
    prefixTo888 segment888To892

theorem segment892To896 :
    stoppedRun 892 state892 4 = some state896 :=
  stoppedBatch%

theorem prefixTo896 :
    stoppedRun 864 initial 32 = some state896 :=
  stoppedRun_join (start:=864) (m:=28) (n:=4)
    prefixTo892 segment892To896

theorem checked : stoppedRun 864 initial 32 = some terminal :=
  prefixTo896

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace864To896
