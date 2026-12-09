import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace64To96

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state64 : State := ⟨⟨(packedColumn% "boundary-0064.bin" 0), (packedColumn% "boundary-0064.bin" 1)⟩, ⟨(packedColumn% "boundary-0064.bin" 2), (packedColumn% "boundary-0064.bin" 3)⟩, (packedColumn% "boundary-0064.bin" 4)⟩
def state68 : State := ⟨⟨(packedColumn% "boundary-0068.bin" 0), (packedColumn% "boundary-0068.bin" 1)⟩, ⟨(packedColumn% "boundary-0068.bin" 2), (packedColumn% "boundary-0068.bin" 3)⟩, (packedColumn% "boundary-0068.bin" 4)⟩
def state72 : State := ⟨⟨(packedColumn% "boundary-0072.bin" 0), (packedColumn% "boundary-0072.bin" 1)⟩, ⟨(packedColumn% "boundary-0072.bin" 2), (packedColumn% "boundary-0072.bin" 3)⟩, (packedColumn% "boundary-0072.bin" 4)⟩
def state76 : State := ⟨⟨(packedColumn% "boundary-0076.bin" 0), (packedColumn% "boundary-0076.bin" 1)⟩, ⟨(packedColumn% "boundary-0076.bin" 2), (packedColumn% "boundary-0076.bin" 3)⟩, (packedColumn% "boundary-0076.bin" 4)⟩
def state80 : State := ⟨⟨(packedColumn% "boundary-0080.bin" 0), (packedColumn% "boundary-0080.bin" 1)⟩, ⟨(packedColumn% "boundary-0080.bin" 2), (packedColumn% "boundary-0080.bin" 3)⟩, (packedColumn% "boundary-0080.bin" 4)⟩
def state84 : State := ⟨⟨(packedColumn% "boundary-0084.bin" 0), (packedColumn% "boundary-0084.bin" 1)⟩, ⟨(packedColumn% "boundary-0084.bin" 2), (packedColumn% "boundary-0084.bin" 3)⟩, (packedColumn% "boundary-0084.bin" 4)⟩
def state88 : State := ⟨⟨(packedColumn% "boundary-0088.bin" 0), (packedColumn% "boundary-0088.bin" 1)⟩, ⟨(packedColumn% "boundary-0088.bin" 2), (packedColumn% "boundary-0088.bin" 3)⟩, (packedColumn% "boundary-0088.bin" 4)⟩
def state92 : State := ⟨⟨(packedColumn% "boundary-0092.bin" 0), (packedColumn% "boundary-0092.bin" 1)⟩, ⟨(packedColumn% "boundary-0092.bin" 2), (packedColumn% "boundary-0092.bin" 3)⟩, (packedColumn% "boundary-0092.bin" 4)⟩
def state96 : State := ⟨⟨(packedColumn% "boundary-0096.bin" 0), (packedColumn% "boundary-0096.bin" 1)⟩, ⟨(packedColumn% "boundary-0096.bin" 2), (packedColumn% "boundary-0096.bin" 3)⟩, (packedColumn% "boundary-0096.bin" 4)⟩
def initial : State := state64
def terminal : State := state96

theorem segment64To68 :
    stoppedRun 64 state64 4 = some state68 :=
  stoppedBatch%

theorem prefixTo68 :
    stoppedRun 64 initial 4 = some state68 :=
  segment64To68

theorem segment68To72 :
    stoppedRun 68 state68 4 = some state72 :=
  stoppedBatch%

theorem prefixTo72 :
    stoppedRun 64 initial 8 = some state72 :=
  stoppedRun_join (start:=64) (m:=4) (n:=4)
    prefixTo68 segment68To72

theorem segment72To76 :
    stoppedRun 72 state72 4 = some state76 :=
  stoppedBatch%

theorem prefixTo76 :
    stoppedRun 64 initial 12 = some state76 :=
  stoppedRun_join (start:=64) (m:=8) (n:=4)
    prefixTo72 segment72To76

theorem segment76To80 :
    stoppedRun 76 state76 4 = some state80 :=
  stoppedBatch%

theorem prefixTo80 :
    stoppedRun 64 initial 16 = some state80 :=
  stoppedRun_join (start:=64) (m:=12) (n:=4)
    prefixTo76 segment76To80

theorem segment80To84 :
    stoppedRun 80 state80 4 = some state84 :=
  stoppedBatch%

theorem prefixTo84 :
    stoppedRun 64 initial 20 = some state84 :=
  stoppedRun_join (start:=64) (m:=16) (n:=4)
    prefixTo80 segment80To84

theorem segment84To88 :
    stoppedRun 84 state84 4 = some state88 :=
  stoppedBatch%

theorem prefixTo88 :
    stoppedRun 64 initial 24 = some state88 :=
  stoppedRun_join (start:=64) (m:=20) (n:=4)
    prefixTo84 segment84To88

theorem segment88To92 :
    stoppedRun 88 state88 4 = some state92 :=
  stoppedBatch%

theorem prefixTo92 :
    stoppedRun 64 initial 28 = some state92 :=
  stoppedRun_join (start:=64) (m:=24) (n:=4)
    prefixTo88 segment88To92

theorem segment92To96 :
    stoppedRun 92 state92 4 = some state96 :=
  stoppedBatch%

theorem prefixTo96 :
    stoppedRun 64 initial 32 = some state96 :=
  stoppedRun_join (start:=64) (m:=28) (n:=4)
    prefixTo92 segment92To96

theorem checked : stoppedRun 64 initial 32 = some terminal :=
  prefixTo96

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace64To96
