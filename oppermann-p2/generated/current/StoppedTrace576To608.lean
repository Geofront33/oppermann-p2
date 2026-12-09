import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace576To608

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state576 : State := ⟨⟨(packedColumn% "boundary-0576.bin" 0), (packedColumn% "boundary-0576.bin" 1)⟩, ⟨(packedColumn% "boundary-0576.bin" 2), (packedColumn% "boundary-0576.bin" 3)⟩, (packedColumn% "boundary-0576.bin" 4)⟩
def state580 : State := ⟨⟨(packedColumn% "boundary-0580.bin" 0), (packedColumn% "boundary-0580.bin" 1)⟩, ⟨(packedColumn% "boundary-0580.bin" 2), (packedColumn% "boundary-0580.bin" 3)⟩, (packedColumn% "boundary-0580.bin" 4)⟩
def state584 : State := ⟨⟨(packedColumn% "boundary-0584.bin" 0), (packedColumn% "boundary-0584.bin" 1)⟩, ⟨(packedColumn% "boundary-0584.bin" 2), (packedColumn% "boundary-0584.bin" 3)⟩, (packedColumn% "boundary-0584.bin" 4)⟩
def state588 : State := ⟨⟨(packedColumn% "boundary-0588.bin" 0), (packedColumn% "boundary-0588.bin" 1)⟩, ⟨(packedColumn% "boundary-0588.bin" 2), (packedColumn% "boundary-0588.bin" 3)⟩, (packedColumn% "boundary-0588.bin" 4)⟩
def state592 : State := ⟨⟨(packedColumn% "boundary-0592.bin" 0), (packedColumn% "boundary-0592.bin" 1)⟩, ⟨(packedColumn% "boundary-0592.bin" 2), (packedColumn% "boundary-0592.bin" 3)⟩, (packedColumn% "boundary-0592.bin" 4)⟩
def state596 : State := ⟨⟨(packedColumn% "boundary-0596.bin" 0), (packedColumn% "boundary-0596.bin" 1)⟩, ⟨(packedColumn% "boundary-0596.bin" 2), (packedColumn% "boundary-0596.bin" 3)⟩, (packedColumn% "boundary-0596.bin" 4)⟩
def state600 : State := ⟨⟨(packedColumn% "boundary-0600.bin" 0), (packedColumn% "boundary-0600.bin" 1)⟩, ⟨(packedColumn% "boundary-0600.bin" 2), (packedColumn% "boundary-0600.bin" 3)⟩, (packedColumn% "boundary-0600.bin" 4)⟩
def state604 : State := ⟨⟨(packedColumn% "boundary-0604.bin" 0), (packedColumn% "boundary-0604.bin" 1)⟩, ⟨(packedColumn% "boundary-0604.bin" 2), (packedColumn% "boundary-0604.bin" 3)⟩, (packedColumn% "boundary-0604.bin" 4)⟩
def state608 : State := ⟨⟨(packedColumn% "boundary-0608.bin" 0), (packedColumn% "boundary-0608.bin" 1)⟩, ⟨(packedColumn% "boundary-0608.bin" 2), (packedColumn% "boundary-0608.bin" 3)⟩, (packedColumn% "boundary-0608.bin" 4)⟩
def initial : State := state576
def terminal : State := state608

theorem segment576To580 :
    stoppedRun 576 state576 4 = some state580 :=
  stoppedBatch%

theorem prefixTo580 :
    stoppedRun 576 initial 4 = some state580 :=
  segment576To580

theorem segment580To584 :
    stoppedRun 580 state580 4 = some state584 :=
  stoppedBatch%

theorem prefixTo584 :
    stoppedRun 576 initial 8 = some state584 :=
  stoppedRun_join (start:=576) (m:=4) (n:=4)
    prefixTo580 segment580To584

theorem segment584To588 :
    stoppedRun 584 state584 4 = some state588 :=
  stoppedBatch%

theorem prefixTo588 :
    stoppedRun 576 initial 12 = some state588 :=
  stoppedRun_join (start:=576) (m:=8) (n:=4)
    prefixTo584 segment584To588

theorem segment588To592 :
    stoppedRun 588 state588 4 = some state592 :=
  stoppedBatch%

theorem prefixTo592 :
    stoppedRun 576 initial 16 = some state592 :=
  stoppedRun_join (start:=576) (m:=12) (n:=4)
    prefixTo588 segment588To592

theorem segment592To596 :
    stoppedRun 592 state592 4 = some state596 :=
  stoppedBatch%

theorem prefixTo596 :
    stoppedRun 576 initial 20 = some state596 :=
  stoppedRun_join (start:=576) (m:=16) (n:=4)
    prefixTo592 segment592To596

theorem segment596To600 :
    stoppedRun 596 state596 4 = some state600 :=
  stoppedBatch%

theorem prefixTo600 :
    stoppedRun 576 initial 24 = some state600 :=
  stoppedRun_join (start:=576) (m:=20) (n:=4)
    prefixTo596 segment596To600

theorem segment600To604 :
    stoppedRun 600 state600 4 = some state604 :=
  stoppedBatch%

theorem prefixTo604 :
    stoppedRun 576 initial 28 = some state604 :=
  stoppedRun_join (start:=576) (m:=24) (n:=4)
    prefixTo600 segment600To604

theorem segment604To608 :
    stoppedRun 604 state604 4 = some state608 :=
  stoppedBatch%

theorem prefixTo608 :
    stoppedRun 576 initial 32 = some state608 :=
  stoppedRun_join (start:=576) (m:=28) (n:=4)
    prefixTo604 segment604To608

theorem checked : stoppedRun 576 initial 32 = some terminal :=
  prefixTo608

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace576To608
