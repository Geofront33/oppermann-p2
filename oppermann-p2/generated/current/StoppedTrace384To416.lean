import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace384To416

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state384 : State := ⟨⟨(packedColumn% "boundary-0384.bin" 0), (packedColumn% "boundary-0384.bin" 1)⟩, ⟨(packedColumn% "boundary-0384.bin" 2), (packedColumn% "boundary-0384.bin" 3)⟩, (packedColumn% "boundary-0384.bin" 4)⟩
def state388 : State := ⟨⟨(packedColumn% "boundary-0388.bin" 0), (packedColumn% "boundary-0388.bin" 1)⟩, ⟨(packedColumn% "boundary-0388.bin" 2), (packedColumn% "boundary-0388.bin" 3)⟩, (packedColumn% "boundary-0388.bin" 4)⟩
def state392 : State := ⟨⟨(packedColumn% "boundary-0392.bin" 0), (packedColumn% "boundary-0392.bin" 1)⟩, ⟨(packedColumn% "boundary-0392.bin" 2), (packedColumn% "boundary-0392.bin" 3)⟩, (packedColumn% "boundary-0392.bin" 4)⟩
def state396 : State := ⟨⟨(packedColumn% "boundary-0396.bin" 0), (packedColumn% "boundary-0396.bin" 1)⟩, ⟨(packedColumn% "boundary-0396.bin" 2), (packedColumn% "boundary-0396.bin" 3)⟩, (packedColumn% "boundary-0396.bin" 4)⟩
def state400 : State := ⟨⟨(packedColumn% "boundary-0400.bin" 0), (packedColumn% "boundary-0400.bin" 1)⟩, ⟨(packedColumn% "boundary-0400.bin" 2), (packedColumn% "boundary-0400.bin" 3)⟩, (packedColumn% "boundary-0400.bin" 4)⟩
def state404 : State := ⟨⟨(packedColumn% "boundary-0404.bin" 0), (packedColumn% "boundary-0404.bin" 1)⟩, ⟨(packedColumn% "boundary-0404.bin" 2), (packedColumn% "boundary-0404.bin" 3)⟩, (packedColumn% "boundary-0404.bin" 4)⟩
def state408 : State := ⟨⟨(packedColumn% "boundary-0408.bin" 0), (packedColumn% "boundary-0408.bin" 1)⟩, ⟨(packedColumn% "boundary-0408.bin" 2), (packedColumn% "boundary-0408.bin" 3)⟩, (packedColumn% "boundary-0408.bin" 4)⟩
def state412 : State := ⟨⟨(packedColumn% "boundary-0412.bin" 0), (packedColumn% "boundary-0412.bin" 1)⟩, ⟨(packedColumn% "boundary-0412.bin" 2), (packedColumn% "boundary-0412.bin" 3)⟩, (packedColumn% "boundary-0412.bin" 4)⟩
def state416 : State := ⟨⟨(packedColumn% "boundary-0416.bin" 0), (packedColumn% "boundary-0416.bin" 1)⟩, ⟨(packedColumn% "boundary-0416.bin" 2), (packedColumn% "boundary-0416.bin" 3)⟩, (packedColumn% "boundary-0416.bin" 4)⟩
def initial : State := state384
def terminal : State := state416

theorem segment384To388 :
    stoppedRun 384 state384 4 = some state388 :=
  stoppedBatch%

theorem prefixTo388 :
    stoppedRun 384 initial 4 = some state388 :=
  segment384To388

theorem segment388To392 :
    stoppedRun 388 state388 4 = some state392 :=
  stoppedBatch%

theorem prefixTo392 :
    stoppedRun 384 initial 8 = some state392 :=
  stoppedRun_join (start:=384) (m:=4) (n:=4)
    prefixTo388 segment388To392

theorem segment392To396 :
    stoppedRun 392 state392 4 = some state396 :=
  stoppedBatch%

theorem prefixTo396 :
    stoppedRun 384 initial 12 = some state396 :=
  stoppedRun_join (start:=384) (m:=8) (n:=4)
    prefixTo392 segment392To396

theorem segment396To400 :
    stoppedRun 396 state396 4 = some state400 :=
  stoppedBatch%

theorem prefixTo400 :
    stoppedRun 384 initial 16 = some state400 :=
  stoppedRun_join (start:=384) (m:=12) (n:=4)
    prefixTo396 segment396To400

theorem segment400To404 :
    stoppedRun 400 state400 4 = some state404 :=
  stoppedBatch%

theorem prefixTo404 :
    stoppedRun 384 initial 20 = some state404 :=
  stoppedRun_join (start:=384) (m:=16) (n:=4)
    prefixTo400 segment400To404

theorem segment404To408 :
    stoppedRun 404 state404 4 = some state408 :=
  stoppedBatch%

theorem prefixTo408 :
    stoppedRun 384 initial 24 = some state408 :=
  stoppedRun_join (start:=384) (m:=20) (n:=4)
    prefixTo404 segment404To408

theorem segment408To412 :
    stoppedRun 408 state408 4 = some state412 :=
  stoppedBatch%

theorem prefixTo412 :
    stoppedRun 384 initial 28 = some state412 :=
  stoppedRun_join (start:=384) (m:=24) (n:=4)
    prefixTo408 segment408To412

theorem segment412To416 :
    stoppedRun 412 state412 4 = some state416 :=
  stoppedBatch%

theorem prefixTo416 :
    stoppedRun 384 initial 32 = some state416 :=
  stoppedRun_join (start:=384) (m:=28) (n:=4)
    prefixTo412 segment412To416

theorem checked : stoppedRun 384 initial 32 = some terminal :=
  prefixTo416

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace384To416
