import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace544To576

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state544 : State := ⟨⟨(packedColumn% "boundary-0544.bin" 0), (packedColumn% "boundary-0544.bin" 1)⟩, ⟨(packedColumn% "boundary-0544.bin" 2), (packedColumn% "boundary-0544.bin" 3)⟩, (packedColumn% "boundary-0544.bin" 4)⟩
def state548 : State := ⟨⟨(packedColumn% "boundary-0548.bin" 0), (packedColumn% "boundary-0548.bin" 1)⟩, ⟨(packedColumn% "boundary-0548.bin" 2), (packedColumn% "boundary-0548.bin" 3)⟩, (packedColumn% "boundary-0548.bin" 4)⟩
def state552 : State := ⟨⟨(packedColumn% "boundary-0552.bin" 0), (packedColumn% "boundary-0552.bin" 1)⟩, ⟨(packedColumn% "boundary-0552.bin" 2), (packedColumn% "boundary-0552.bin" 3)⟩, (packedColumn% "boundary-0552.bin" 4)⟩
def state556 : State := ⟨⟨(packedColumn% "boundary-0556.bin" 0), (packedColumn% "boundary-0556.bin" 1)⟩, ⟨(packedColumn% "boundary-0556.bin" 2), (packedColumn% "boundary-0556.bin" 3)⟩, (packedColumn% "boundary-0556.bin" 4)⟩
def state560 : State := ⟨⟨(packedColumn% "boundary-0560.bin" 0), (packedColumn% "boundary-0560.bin" 1)⟩, ⟨(packedColumn% "boundary-0560.bin" 2), (packedColumn% "boundary-0560.bin" 3)⟩, (packedColumn% "boundary-0560.bin" 4)⟩
def state564 : State := ⟨⟨(packedColumn% "boundary-0564.bin" 0), (packedColumn% "boundary-0564.bin" 1)⟩, ⟨(packedColumn% "boundary-0564.bin" 2), (packedColumn% "boundary-0564.bin" 3)⟩, (packedColumn% "boundary-0564.bin" 4)⟩
def state568 : State := ⟨⟨(packedColumn% "boundary-0568.bin" 0), (packedColumn% "boundary-0568.bin" 1)⟩, ⟨(packedColumn% "boundary-0568.bin" 2), (packedColumn% "boundary-0568.bin" 3)⟩, (packedColumn% "boundary-0568.bin" 4)⟩
def state572 : State := ⟨⟨(packedColumn% "boundary-0572.bin" 0), (packedColumn% "boundary-0572.bin" 1)⟩, ⟨(packedColumn% "boundary-0572.bin" 2), (packedColumn% "boundary-0572.bin" 3)⟩, (packedColumn% "boundary-0572.bin" 4)⟩
def state576 : State := ⟨⟨(packedColumn% "boundary-0576.bin" 0), (packedColumn% "boundary-0576.bin" 1)⟩, ⟨(packedColumn% "boundary-0576.bin" 2), (packedColumn% "boundary-0576.bin" 3)⟩, (packedColumn% "boundary-0576.bin" 4)⟩
def initial : State := state544
def terminal : State := state576

theorem segment544To548 :
    stoppedRun 544 state544 4 = some state548 :=
  stoppedBatch%

theorem prefixTo548 :
    stoppedRun 544 initial 4 = some state548 :=
  segment544To548

theorem segment548To552 :
    stoppedRun 548 state548 4 = some state552 :=
  stoppedBatch%

theorem prefixTo552 :
    stoppedRun 544 initial 8 = some state552 :=
  stoppedRun_join (start:=544) (m:=4) (n:=4)
    prefixTo548 segment548To552

theorem segment552To556 :
    stoppedRun 552 state552 4 = some state556 :=
  stoppedBatch%

theorem prefixTo556 :
    stoppedRun 544 initial 12 = some state556 :=
  stoppedRun_join (start:=544) (m:=8) (n:=4)
    prefixTo552 segment552To556

theorem segment556To560 :
    stoppedRun 556 state556 4 = some state560 :=
  stoppedBatch%

theorem prefixTo560 :
    stoppedRun 544 initial 16 = some state560 :=
  stoppedRun_join (start:=544) (m:=12) (n:=4)
    prefixTo556 segment556To560

theorem segment560To564 :
    stoppedRun 560 state560 4 = some state564 :=
  stoppedBatch%

theorem prefixTo564 :
    stoppedRun 544 initial 20 = some state564 :=
  stoppedRun_join (start:=544) (m:=16) (n:=4)
    prefixTo560 segment560To564

theorem segment564To568 :
    stoppedRun 564 state564 4 = some state568 :=
  stoppedBatch%

theorem prefixTo568 :
    stoppedRun 544 initial 24 = some state568 :=
  stoppedRun_join (start:=544) (m:=20) (n:=4)
    prefixTo564 segment564To568

theorem segment568To572 :
    stoppedRun 568 state568 4 = some state572 :=
  stoppedBatch%

theorem prefixTo572 :
    stoppedRun 544 initial 28 = some state572 :=
  stoppedRun_join (start:=544) (m:=24) (n:=4)
    prefixTo568 segment568To572

theorem segment572To576 :
    stoppedRun 572 state572 4 = some state576 :=
  stoppedBatch%

theorem prefixTo576 :
    stoppedRun 544 initial 32 = some state576 :=
  stoppedRun_join (start:=544) (m:=28) (n:=4)
    prefixTo572 segment572To576

theorem checked : stoppedRun 544 initial 32 = some terminal :=
  prefixTo576

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace544To576
