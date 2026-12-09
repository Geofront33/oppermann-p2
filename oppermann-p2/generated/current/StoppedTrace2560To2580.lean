import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2560To2580

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2560 : State := ⟨⟨(packedColumn% "boundary-2560.bin" 0), (packedColumn% "boundary-2560.bin" 1)⟩, ⟨(packedColumn% "boundary-2560.bin" 2), (packedColumn% "boundary-2560.bin" 3)⟩, (packedColumn% "boundary-2560.bin" 4)⟩
def state2564 : State := ⟨⟨(packedColumn% "boundary-2564.bin" 0), (packedColumn% "boundary-2564.bin" 1)⟩, ⟨(packedColumn% "boundary-2564.bin" 2), (packedColumn% "boundary-2564.bin" 3)⟩, (packedColumn% "boundary-2564.bin" 4)⟩
def state2568 : State := ⟨⟨(packedColumn% "boundary-2568.bin" 0), (packedColumn% "boundary-2568.bin" 1)⟩, ⟨(packedColumn% "boundary-2568.bin" 2), (packedColumn% "boundary-2568.bin" 3)⟩, (packedColumn% "boundary-2568.bin" 4)⟩
def state2572 : State := ⟨⟨(packedColumn% "boundary-2572.bin" 0), (packedColumn% "boundary-2572.bin" 1)⟩, ⟨(packedColumn% "boundary-2572.bin" 2), (packedColumn% "boundary-2572.bin" 3)⟩, (packedColumn% "boundary-2572.bin" 4)⟩
def state2576 : State := ⟨⟨(packedColumn% "boundary-2576.bin" 0), (packedColumn% "boundary-2576.bin" 1)⟩, ⟨(packedColumn% "boundary-2576.bin" 2), (packedColumn% "boundary-2576.bin" 3)⟩, (packedColumn% "boundary-2576.bin" 4)⟩
def state2580 : State := ⟨⟨(packedColumn% "boundary-2580.bin" 0), (packedColumn% "boundary-2580.bin" 1)⟩, ⟨(packedColumn% "boundary-2580.bin" 2), (packedColumn% "boundary-2580.bin" 3)⟩, (packedColumn% "boundary-2580.bin" 4)⟩
def initial : State := state2560
def terminal : State := state2580

theorem segment2560To2564 :
    stoppedRun 2560 state2560 4 = some state2564 :=
  stoppedBatch%

theorem prefixTo2564 :
    stoppedRun 2560 initial 4 = some state2564 :=
  segment2560To2564

theorem segment2564To2568 :
    stoppedRun 2564 state2564 4 = some state2568 :=
  stoppedBatch%

theorem prefixTo2568 :
    stoppedRun 2560 initial 8 = some state2568 :=
  stoppedRun_join (start:=2560) (m:=4) (n:=4)
    prefixTo2564 segment2564To2568

theorem segment2568To2572 :
    stoppedRun 2568 state2568 4 = some state2572 :=
  stoppedBatch%

theorem prefixTo2572 :
    stoppedRun 2560 initial 12 = some state2572 :=
  stoppedRun_join (start:=2560) (m:=8) (n:=4)
    prefixTo2568 segment2568To2572

theorem segment2572To2576 :
    stoppedRun 2572 state2572 4 = some state2576 :=
  stoppedBatch%

theorem prefixTo2576 :
    stoppedRun 2560 initial 16 = some state2576 :=
  stoppedRun_join (start:=2560) (m:=12) (n:=4)
    prefixTo2572 segment2572To2576

theorem segment2576To2580 :
    stoppedRun 2576 state2576 4 = some state2580 :=
  stoppedBatch%

theorem prefixTo2580 :
    stoppedRun 2560 initial 20 = some state2580 :=
  stoppedRun_join (start:=2560) (m:=16) (n:=4)
    prefixTo2576 segment2576To2580

theorem checked : stoppedRun 2560 initial 20 = some terminal :=
  prefixTo2580

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2560To2580
