import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace256To288

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state256 : State := ⟨⟨(packedColumn% "boundary-0256.bin" 0), (packedColumn% "boundary-0256.bin" 1)⟩, ⟨(packedColumn% "boundary-0256.bin" 2), (packedColumn% "boundary-0256.bin" 3)⟩, (packedColumn% "boundary-0256.bin" 4)⟩
def state260 : State := ⟨⟨(packedColumn% "boundary-0260.bin" 0), (packedColumn% "boundary-0260.bin" 1)⟩, ⟨(packedColumn% "boundary-0260.bin" 2), (packedColumn% "boundary-0260.bin" 3)⟩, (packedColumn% "boundary-0260.bin" 4)⟩
def state264 : State := ⟨⟨(packedColumn% "boundary-0264.bin" 0), (packedColumn% "boundary-0264.bin" 1)⟩, ⟨(packedColumn% "boundary-0264.bin" 2), (packedColumn% "boundary-0264.bin" 3)⟩, (packedColumn% "boundary-0264.bin" 4)⟩
def state268 : State := ⟨⟨(packedColumn% "boundary-0268.bin" 0), (packedColumn% "boundary-0268.bin" 1)⟩, ⟨(packedColumn% "boundary-0268.bin" 2), (packedColumn% "boundary-0268.bin" 3)⟩, (packedColumn% "boundary-0268.bin" 4)⟩
def state272 : State := ⟨⟨(packedColumn% "boundary-0272.bin" 0), (packedColumn% "boundary-0272.bin" 1)⟩, ⟨(packedColumn% "boundary-0272.bin" 2), (packedColumn% "boundary-0272.bin" 3)⟩, (packedColumn% "boundary-0272.bin" 4)⟩
def state276 : State := ⟨⟨(packedColumn% "boundary-0276.bin" 0), (packedColumn% "boundary-0276.bin" 1)⟩, ⟨(packedColumn% "boundary-0276.bin" 2), (packedColumn% "boundary-0276.bin" 3)⟩, (packedColumn% "boundary-0276.bin" 4)⟩
def state280 : State := ⟨⟨(packedColumn% "boundary-0280.bin" 0), (packedColumn% "boundary-0280.bin" 1)⟩, ⟨(packedColumn% "boundary-0280.bin" 2), (packedColumn% "boundary-0280.bin" 3)⟩, (packedColumn% "boundary-0280.bin" 4)⟩
def state284 : State := ⟨⟨(packedColumn% "boundary-0284.bin" 0), (packedColumn% "boundary-0284.bin" 1)⟩, ⟨(packedColumn% "boundary-0284.bin" 2), (packedColumn% "boundary-0284.bin" 3)⟩, (packedColumn% "boundary-0284.bin" 4)⟩
def state288 : State := ⟨⟨(packedColumn% "boundary-0288.bin" 0), (packedColumn% "boundary-0288.bin" 1)⟩, ⟨(packedColumn% "boundary-0288.bin" 2), (packedColumn% "boundary-0288.bin" 3)⟩, (packedColumn% "boundary-0288.bin" 4)⟩
def initial : State := state256
def terminal : State := state288

theorem segment256To260 :
    stoppedRun 256 state256 4 = some state260 :=
  stoppedBatch%

theorem prefixTo260 :
    stoppedRun 256 initial 4 = some state260 :=
  segment256To260

theorem segment260To264 :
    stoppedRun 260 state260 4 = some state264 :=
  stoppedBatch%

theorem prefixTo264 :
    stoppedRun 256 initial 8 = some state264 :=
  stoppedRun_join (start:=256) (m:=4) (n:=4)
    prefixTo260 segment260To264

theorem segment264To268 :
    stoppedRun 264 state264 4 = some state268 :=
  stoppedBatch%

theorem prefixTo268 :
    stoppedRun 256 initial 12 = some state268 :=
  stoppedRun_join (start:=256) (m:=8) (n:=4)
    prefixTo264 segment264To268

theorem segment268To272 :
    stoppedRun 268 state268 4 = some state272 :=
  stoppedBatch%

theorem prefixTo272 :
    stoppedRun 256 initial 16 = some state272 :=
  stoppedRun_join (start:=256) (m:=12) (n:=4)
    prefixTo268 segment268To272

theorem segment272To276 :
    stoppedRun 272 state272 4 = some state276 :=
  stoppedBatch%

theorem prefixTo276 :
    stoppedRun 256 initial 20 = some state276 :=
  stoppedRun_join (start:=256) (m:=16) (n:=4)
    prefixTo272 segment272To276

theorem segment276To280 :
    stoppedRun 276 state276 4 = some state280 :=
  stoppedBatch%

theorem prefixTo280 :
    stoppedRun 256 initial 24 = some state280 :=
  stoppedRun_join (start:=256) (m:=20) (n:=4)
    prefixTo276 segment276To280

theorem segment280To284 :
    stoppedRun 280 state280 4 = some state284 :=
  stoppedBatch%

theorem prefixTo284 :
    stoppedRun 256 initial 28 = some state284 :=
  stoppedRun_join (start:=256) (m:=24) (n:=4)
    prefixTo280 segment280To284

theorem segment284To288 :
    stoppedRun 284 state284 4 = some state288 :=
  stoppedBatch%

theorem prefixTo288 :
    stoppedRun 256 initial 32 = some state288 :=
  stoppedRun_join (start:=256) (m:=28) (n:=4)
    prefixTo284 segment284To288

theorem checked : stoppedRun 256 initial 32 = some terminal :=
  prefixTo288

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace256To288
