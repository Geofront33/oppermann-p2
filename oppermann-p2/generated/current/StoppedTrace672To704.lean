import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace672To704

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state672 : State := ⟨⟨(packedColumn% "boundary-0672.bin" 0), (packedColumn% "boundary-0672.bin" 1)⟩, ⟨(packedColumn% "boundary-0672.bin" 2), (packedColumn% "boundary-0672.bin" 3)⟩, (packedColumn% "boundary-0672.bin" 4)⟩
def state676 : State := ⟨⟨(packedColumn% "boundary-0676.bin" 0), (packedColumn% "boundary-0676.bin" 1)⟩, ⟨(packedColumn% "boundary-0676.bin" 2), (packedColumn% "boundary-0676.bin" 3)⟩, (packedColumn% "boundary-0676.bin" 4)⟩
def state680 : State := ⟨⟨(packedColumn% "boundary-0680.bin" 0), (packedColumn% "boundary-0680.bin" 1)⟩, ⟨(packedColumn% "boundary-0680.bin" 2), (packedColumn% "boundary-0680.bin" 3)⟩, (packedColumn% "boundary-0680.bin" 4)⟩
def state684 : State := ⟨⟨(packedColumn% "boundary-0684.bin" 0), (packedColumn% "boundary-0684.bin" 1)⟩, ⟨(packedColumn% "boundary-0684.bin" 2), (packedColumn% "boundary-0684.bin" 3)⟩, (packedColumn% "boundary-0684.bin" 4)⟩
def state688 : State := ⟨⟨(packedColumn% "boundary-0688.bin" 0), (packedColumn% "boundary-0688.bin" 1)⟩, ⟨(packedColumn% "boundary-0688.bin" 2), (packedColumn% "boundary-0688.bin" 3)⟩, (packedColumn% "boundary-0688.bin" 4)⟩
def state692 : State := ⟨⟨(packedColumn% "boundary-0692.bin" 0), (packedColumn% "boundary-0692.bin" 1)⟩, ⟨(packedColumn% "boundary-0692.bin" 2), (packedColumn% "boundary-0692.bin" 3)⟩, (packedColumn% "boundary-0692.bin" 4)⟩
def state696 : State := ⟨⟨(packedColumn% "boundary-0696.bin" 0), (packedColumn% "boundary-0696.bin" 1)⟩, ⟨(packedColumn% "boundary-0696.bin" 2), (packedColumn% "boundary-0696.bin" 3)⟩, (packedColumn% "boundary-0696.bin" 4)⟩
def state700 : State := ⟨⟨(packedColumn% "boundary-0700.bin" 0), (packedColumn% "boundary-0700.bin" 1)⟩, ⟨(packedColumn% "boundary-0700.bin" 2), (packedColumn% "boundary-0700.bin" 3)⟩, (packedColumn% "boundary-0700.bin" 4)⟩
def state704 : State := ⟨⟨(packedColumn% "boundary-0704.bin" 0), (packedColumn% "boundary-0704.bin" 1)⟩, ⟨(packedColumn% "boundary-0704.bin" 2), (packedColumn% "boundary-0704.bin" 3)⟩, (packedColumn% "boundary-0704.bin" 4)⟩
def initial : State := state672
def terminal : State := state704

theorem segment672To676 :
    stoppedRun 672 state672 4 = some state676 :=
  stoppedBatch%

theorem prefixTo676 :
    stoppedRun 672 initial 4 = some state676 :=
  segment672To676

theorem segment676To680 :
    stoppedRun 676 state676 4 = some state680 :=
  stoppedBatch%

theorem prefixTo680 :
    stoppedRun 672 initial 8 = some state680 :=
  stoppedRun_join (start:=672) (m:=4) (n:=4)
    prefixTo676 segment676To680

theorem segment680To684 :
    stoppedRun 680 state680 4 = some state684 :=
  stoppedBatch%

theorem prefixTo684 :
    stoppedRun 672 initial 12 = some state684 :=
  stoppedRun_join (start:=672) (m:=8) (n:=4)
    prefixTo680 segment680To684

theorem segment684To688 :
    stoppedRun 684 state684 4 = some state688 :=
  stoppedBatch%

theorem prefixTo688 :
    stoppedRun 672 initial 16 = some state688 :=
  stoppedRun_join (start:=672) (m:=12) (n:=4)
    prefixTo684 segment684To688

theorem segment688To692 :
    stoppedRun 688 state688 4 = some state692 :=
  stoppedBatch%

theorem prefixTo692 :
    stoppedRun 672 initial 20 = some state692 :=
  stoppedRun_join (start:=672) (m:=16) (n:=4)
    prefixTo688 segment688To692

theorem segment692To696 :
    stoppedRun 692 state692 4 = some state696 :=
  stoppedBatch%

theorem prefixTo696 :
    stoppedRun 672 initial 24 = some state696 :=
  stoppedRun_join (start:=672) (m:=20) (n:=4)
    prefixTo692 segment692To696

theorem segment696To700 :
    stoppedRun 696 state696 4 = some state700 :=
  stoppedBatch%

theorem prefixTo700 :
    stoppedRun 672 initial 28 = some state700 :=
  stoppedRun_join (start:=672) (m:=24) (n:=4)
    prefixTo696 segment696To700

theorem segment700To704 :
    stoppedRun 700 state700 4 = some state704 :=
  stoppedBatch%

theorem prefixTo704 :
    stoppedRun 672 initial 32 = some state704 :=
  stoppedRun_join (start:=672) (m:=28) (n:=4)
    prefixTo700 segment700To704

theorem checked : stoppedRun 672 initial 32 = some terminal :=
  prefixTo704

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace672To704
