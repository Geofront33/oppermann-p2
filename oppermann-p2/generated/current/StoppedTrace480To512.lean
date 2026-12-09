import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace480To512

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state480 : State := ⟨⟨(packedColumn% "boundary-0480.bin" 0), (packedColumn% "boundary-0480.bin" 1)⟩, ⟨(packedColumn% "boundary-0480.bin" 2), (packedColumn% "boundary-0480.bin" 3)⟩, (packedColumn% "boundary-0480.bin" 4)⟩
def state484 : State := ⟨⟨(packedColumn% "boundary-0484.bin" 0), (packedColumn% "boundary-0484.bin" 1)⟩, ⟨(packedColumn% "boundary-0484.bin" 2), (packedColumn% "boundary-0484.bin" 3)⟩, (packedColumn% "boundary-0484.bin" 4)⟩
def state488 : State := ⟨⟨(packedColumn% "boundary-0488.bin" 0), (packedColumn% "boundary-0488.bin" 1)⟩, ⟨(packedColumn% "boundary-0488.bin" 2), (packedColumn% "boundary-0488.bin" 3)⟩, (packedColumn% "boundary-0488.bin" 4)⟩
def state492 : State := ⟨⟨(packedColumn% "boundary-0492.bin" 0), (packedColumn% "boundary-0492.bin" 1)⟩, ⟨(packedColumn% "boundary-0492.bin" 2), (packedColumn% "boundary-0492.bin" 3)⟩, (packedColumn% "boundary-0492.bin" 4)⟩
def state496 : State := ⟨⟨(packedColumn% "boundary-0496.bin" 0), (packedColumn% "boundary-0496.bin" 1)⟩, ⟨(packedColumn% "boundary-0496.bin" 2), (packedColumn% "boundary-0496.bin" 3)⟩, (packedColumn% "boundary-0496.bin" 4)⟩
def state500 : State := ⟨⟨(packedColumn% "boundary-0500.bin" 0), (packedColumn% "boundary-0500.bin" 1)⟩, ⟨(packedColumn% "boundary-0500.bin" 2), (packedColumn% "boundary-0500.bin" 3)⟩, (packedColumn% "boundary-0500.bin" 4)⟩
def state504 : State := ⟨⟨(packedColumn% "boundary-0504.bin" 0), (packedColumn% "boundary-0504.bin" 1)⟩, ⟨(packedColumn% "boundary-0504.bin" 2), (packedColumn% "boundary-0504.bin" 3)⟩, (packedColumn% "boundary-0504.bin" 4)⟩
def state508 : State := ⟨⟨(packedColumn% "boundary-0508.bin" 0), (packedColumn% "boundary-0508.bin" 1)⟩, ⟨(packedColumn% "boundary-0508.bin" 2), (packedColumn% "boundary-0508.bin" 3)⟩, (packedColumn% "boundary-0508.bin" 4)⟩
def state512 : State := ⟨⟨(packedColumn% "boundary-0512.bin" 0), (packedColumn% "boundary-0512.bin" 1)⟩, ⟨(packedColumn% "boundary-0512.bin" 2), (packedColumn% "boundary-0512.bin" 3)⟩, (packedColumn% "boundary-0512.bin" 4)⟩
def initial : State := state480
def terminal : State := state512

theorem segment480To484 :
    stoppedRun 480 state480 4 = some state484 :=
  stoppedBatch%

theorem prefixTo484 :
    stoppedRun 480 initial 4 = some state484 :=
  segment480To484

theorem segment484To488 :
    stoppedRun 484 state484 4 = some state488 :=
  stoppedBatch%

theorem prefixTo488 :
    stoppedRun 480 initial 8 = some state488 :=
  stoppedRun_join (start:=480) (m:=4) (n:=4)
    prefixTo484 segment484To488

theorem segment488To492 :
    stoppedRun 488 state488 4 = some state492 :=
  stoppedBatch%

theorem prefixTo492 :
    stoppedRun 480 initial 12 = some state492 :=
  stoppedRun_join (start:=480) (m:=8) (n:=4)
    prefixTo488 segment488To492

theorem segment492To496 :
    stoppedRun 492 state492 4 = some state496 :=
  stoppedBatch%

theorem prefixTo496 :
    stoppedRun 480 initial 16 = some state496 :=
  stoppedRun_join (start:=480) (m:=12) (n:=4)
    prefixTo492 segment492To496

theorem segment496To500 :
    stoppedRun 496 state496 4 = some state500 :=
  stoppedBatch%

theorem prefixTo500 :
    stoppedRun 480 initial 20 = some state500 :=
  stoppedRun_join (start:=480) (m:=16) (n:=4)
    prefixTo496 segment496To500

theorem segment500To504 :
    stoppedRun 500 state500 4 = some state504 :=
  stoppedBatch%

theorem prefixTo504 :
    stoppedRun 480 initial 24 = some state504 :=
  stoppedRun_join (start:=480) (m:=20) (n:=4)
    prefixTo500 segment500To504

theorem segment504To508 :
    stoppedRun 504 state504 4 = some state508 :=
  stoppedBatch%

theorem prefixTo508 :
    stoppedRun 480 initial 28 = some state508 :=
  stoppedRun_join (start:=480) (m:=24) (n:=4)
    prefixTo504 segment504To508

theorem segment508To512 :
    stoppedRun 508 state508 4 = some state512 :=
  stoppedBatch%

theorem prefixTo512 :
    stoppedRun 480 initial 32 = some state512 :=
  stoppedRun_join (start:=480) (m:=28) (n:=4)
    prefixTo508 segment508To512

theorem checked : stoppedRun 480 initial 32 = some terminal :=
  prefixTo512

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace480To512
