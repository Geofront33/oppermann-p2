import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace32To64

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state32 : State := ⟨⟨(packedColumn% "boundary-0032.bin" 0), (packedColumn% "boundary-0032.bin" 1)⟩, ⟨(packedColumn% "boundary-0032.bin" 2), (packedColumn% "boundary-0032.bin" 3)⟩, (packedColumn% "boundary-0032.bin" 4)⟩
def state36 : State := ⟨⟨(packedColumn% "boundary-0036.bin" 0), (packedColumn% "boundary-0036.bin" 1)⟩, ⟨(packedColumn% "boundary-0036.bin" 2), (packedColumn% "boundary-0036.bin" 3)⟩, (packedColumn% "boundary-0036.bin" 4)⟩
def state40 : State := ⟨⟨(packedColumn% "boundary-0040.bin" 0), (packedColumn% "boundary-0040.bin" 1)⟩, ⟨(packedColumn% "boundary-0040.bin" 2), (packedColumn% "boundary-0040.bin" 3)⟩, (packedColumn% "boundary-0040.bin" 4)⟩
def state44 : State := ⟨⟨(packedColumn% "boundary-0044.bin" 0), (packedColumn% "boundary-0044.bin" 1)⟩, ⟨(packedColumn% "boundary-0044.bin" 2), (packedColumn% "boundary-0044.bin" 3)⟩, (packedColumn% "boundary-0044.bin" 4)⟩
def state48 : State := ⟨⟨(packedColumn% "boundary-0048.bin" 0), (packedColumn% "boundary-0048.bin" 1)⟩, ⟨(packedColumn% "boundary-0048.bin" 2), (packedColumn% "boundary-0048.bin" 3)⟩, (packedColumn% "boundary-0048.bin" 4)⟩
def state52 : State := ⟨⟨(packedColumn% "boundary-0052.bin" 0), (packedColumn% "boundary-0052.bin" 1)⟩, ⟨(packedColumn% "boundary-0052.bin" 2), (packedColumn% "boundary-0052.bin" 3)⟩, (packedColumn% "boundary-0052.bin" 4)⟩
def state56 : State := ⟨⟨(packedColumn% "boundary-0056.bin" 0), (packedColumn% "boundary-0056.bin" 1)⟩, ⟨(packedColumn% "boundary-0056.bin" 2), (packedColumn% "boundary-0056.bin" 3)⟩, (packedColumn% "boundary-0056.bin" 4)⟩
def state60 : State := ⟨⟨(packedColumn% "boundary-0060.bin" 0), (packedColumn% "boundary-0060.bin" 1)⟩, ⟨(packedColumn% "boundary-0060.bin" 2), (packedColumn% "boundary-0060.bin" 3)⟩, (packedColumn% "boundary-0060.bin" 4)⟩
def state64 : State := ⟨⟨(packedColumn% "boundary-0064.bin" 0), (packedColumn% "boundary-0064.bin" 1)⟩, ⟨(packedColumn% "boundary-0064.bin" 2), (packedColumn% "boundary-0064.bin" 3)⟩, (packedColumn% "boundary-0064.bin" 4)⟩
def initial : State := state32
def terminal : State := state64

theorem segment32To36 :
    stoppedRun 32 state32 4 = some state36 :=
  stoppedBatch%

theorem prefixTo36 :
    stoppedRun 32 initial 4 = some state36 :=
  segment32To36

theorem segment36To40 :
    stoppedRun 36 state36 4 = some state40 :=
  stoppedBatch%

theorem prefixTo40 :
    stoppedRun 32 initial 8 = some state40 :=
  stoppedRun_join (start:=32) (m:=4) (n:=4)
    prefixTo36 segment36To40

theorem segment40To44 :
    stoppedRun 40 state40 4 = some state44 :=
  stoppedBatch%

theorem prefixTo44 :
    stoppedRun 32 initial 12 = some state44 :=
  stoppedRun_join (start:=32) (m:=8) (n:=4)
    prefixTo40 segment40To44

theorem segment44To48 :
    stoppedRun 44 state44 4 = some state48 :=
  stoppedBatch%

theorem prefixTo48 :
    stoppedRun 32 initial 16 = some state48 :=
  stoppedRun_join (start:=32) (m:=12) (n:=4)
    prefixTo44 segment44To48

theorem segment48To52 :
    stoppedRun 48 state48 4 = some state52 :=
  stoppedBatch%

theorem prefixTo52 :
    stoppedRun 32 initial 20 = some state52 :=
  stoppedRun_join (start:=32) (m:=16) (n:=4)
    prefixTo48 segment48To52

theorem segment52To56 :
    stoppedRun 52 state52 4 = some state56 :=
  stoppedBatch%

theorem prefixTo56 :
    stoppedRun 32 initial 24 = some state56 :=
  stoppedRun_join (start:=32) (m:=20) (n:=4)
    prefixTo52 segment52To56

theorem segment56To60 :
    stoppedRun 56 state56 4 = some state60 :=
  stoppedBatch%

theorem prefixTo60 :
    stoppedRun 32 initial 28 = some state60 :=
  stoppedRun_join (start:=32) (m:=24) (n:=4)
    prefixTo56 segment56To60

theorem segment60To64 :
    stoppedRun 60 state60 4 = some state64 :=
  stoppedBatch%

theorem prefixTo64 :
    stoppedRun 32 initial 32 = some state64 :=
  stoppedRun_join (start:=32) (m:=28) (n:=4)
    prefixTo60 segment60To64

theorem checked : stoppedRun 32 initial 32 = some terminal :=
  prefixTo64

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace32To64
