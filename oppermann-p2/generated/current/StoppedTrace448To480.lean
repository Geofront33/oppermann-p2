import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace448To480

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state448 : State := ⟨⟨(packedColumn% "boundary-0448.bin" 0), (packedColumn% "boundary-0448.bin" 1)⟩, ⟨(packedColumn% "boundary-0448.bin" 2), (packedColumn% "boundary-0448.bin" 3)⟩, (packedColumn% "boundary-0448.bin" 4)⟩
def state452 : State := ⟨⟨(packedColumn% "boundary-0452.bin" 0), (packedColumn% "boundary-0452.bin" 1)⟩, ⟨(packedColumn% "boundary-0452.bin" 2), (packedColumn% "boundary-0452.bin" 3)⟩, (packedColumn% "boundary-0452.bin" 4)⟩
def state456 : State := ⟨⟨(packedColumn% "boundary-0456.bin" 0), (packedColumn% "boundary-0456.bin" 1)⟩, ⟨(packedColumn% "boundary-0456.bin" 2), (packedColumn% "boundary-0456.bin" 3)⟩, (packedColumn% "boundary-0456.bin" 4)⟩
def state460 : State := ⟨⟨(packedColumn% "boundary-0460.bin" 0), (packedColumn% "boundary-0460.bin" 1)⟩, ⟨(packedColumn% "boundary-0460.bin" 2), (packedColumn% "boundary-0460.bin" 3)⟩, (packedColumn% "boundary-0460.bin" 4)⟩
def state464 : State := ⟨⟨(packedColumn% "boundary-0464.bin" 0), (packedColumn% "boundary-0464.bin" 1)⟩, ⟨(packedColumn% "boundary-0464.bin" 2), (packedColumn% "boundary-0464.bin" 3)⟩, (packedColumn% "boundary-0464.bin" 4)⟩
def state468 : State := ⟨⟨(packedColumn% "boundary-0468.bin" 0), (packedColumn% "boundary-0468.bin" 1)⟩, ⟨(packedColumn% "boundary-0468.bin" 2), (packedColumn% "boundary-0468.bin" 3)⟩, (packedColumn% "boundary-0468.bin" 4)⟩
def state472 : State := ⟨⟨(packedColumn% "boundary-0472.bin" 0), (packedColumn% "boundary-0472.bin" 1)⟩, ⟨(packedColumn% "boundary-0472.bin" 2), (packedColumn% "boundary-0472.bin" 3)⟩, (packedColumn% "boundary-0472.bin" 4)⟩
def state476 : State := ⟨⟨(packedColumn% "boundary-0476.bin" 0), (packedColumn% "boundary-0476.bin" 1)⟩, ⟨(packedColumn% "boundary-0476.bin" 2), (packedColumn% "boundary-0476.bin" 3)⟩, (packedColumn% "boundary-0476.bin" 4)⟩
def state480 : State := ⟨⟨(packedColumn% "boundary-0480.bin" 0), (packedColumn% "boundary-0480.bin" 1)⟩, ⟨(packedColumn% "boundary-0480.bin" 2), (packedColumn% "boundary-0480.bin" 3)⟩, (packedColumn% "boundary-0480.bin" 4)⟩
def initial : State := state448
def terminal : State := state480

theorem segment448To452 :
    stoppedRun 448 state448 4 = some state452 :=
  stoppedBatch%

theorem prefixTo452 :
    stoppedRun 448 initial 4 = some state452 :=
  segment448To452

theorem segment452To456 :
    stoppedRun 452 state452 4 = some state456 :=
  stoppedBatch%

theorem prefixTo456 :
    stoppedRun 448 initial 8 = some state456 :=
  stoppedRun_join (start:=448) (m:=4) (n:=4)
    prefixTo452 segment452To456

theorem segment456To460 :
    stoppedRun 456 state456 4 = some state460 :=
  stoppedBatch%

theorem prefixTo460 :
    stoppedRun 448 initial 12 = some state460 :=
  stoppedRun_join (start:=448) (m:=8) (n:=4)
    prefixTo456 segment456To460

theorem segment460To464 :
    stoppedRun 460 state460 4 = some state464 :=
  stoppedBatch%

theorem prefixTo464 :
    stoppedRun 448 initial 16 = some state464 :=
  stoppedRun_join (start:=448) (m:=12) (n:=4)
    prefixTo460 segment460To464

theorem segment464To468 :
    stoppedRun 464 state464 4 = some state468 :=
  stoppedBatch%

theorem prefixTo468 :
    stoppedRun 448 initial 20 = some state468 :=
  stoppedRun_join (start:=448) (m:=16) (n:=4)
    prefixTo464 segment464To468

theorem segment468To472 :
    stoppedRun 468 state468 4 = some state472 :=
  stoppedBatch%

theorem prefixTo472 :
    stoppedRun 448 initial 24 = some state472 :=
  stoppedRun_join (start:=448) (m:=20) (n:=4)
    prefixTo468 segment468To472

theorem segment472To476 :
    stoppedRun 472 state472 4 = some state476 :=
  stoppedBatch%

theorem prefixTo476 :
    stoppedRun 448 initial 28 = some state476 :=
  stoppedRun_join (start:=448) (m:=24) (n:=4)
    prefixTo472 segment472To476

theorem segment476To480 :
    stoppedRun 476 state476 4 = some state480 :=
  stoppedBatch%

theorem prefixTo480 :
    stoppedRun 448 initial 32 = some state480 :=
  stoppedRun_join (start:=448) (m:=28) (n:=4)
    prefixTo476 segment476To480

theorem checked : stoppedRun 448 initial 32 = some terminal :=
  prefixTo480

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace448To480
