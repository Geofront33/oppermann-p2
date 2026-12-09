import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace768To800

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state768 : State := ⟨⟨(packedColumn% "boundary-0768.bin" 0), (packedColumn% "boundary-0768.bin" 1)⟩, ⟨(packedColumn% "boundary-0768.bin" 2), (packedColumn% "boundary-0768.bin" 3)⟩, (packedColumn% "boundary-0768.bin" 4)⟩
def state772 : State := ⟨⟨(packedColumn% "boundary-0772.bin" 0), (packedColumn% "boundary-0772.bin" 1)⟩, ⟨(packedColumn% "boundary-0772.bin" 2), (packedColumn% "boundary-0772.bin" 3)⟩, (packedColumn% "boundary-0772.bin" 4)⟩
def state776 : State := ⟨⟨(packedColumn% "boundary-0776.bin" 0), (packedColumn% "boundary-0776.bin" 1)⟩, ⟨(packedColumn% "boundary-0776.bin" 2), (packedColumn% "boundary-0776.bin" 3)⟩, (packedColumn% "boundary-0776.bin" 4)⟩
def state780 : State := ⟨⟨(packedColumn% "boundary-0780.bin" 0), (packedColumn% "boundary-0780.bin" 1)⟩, ⟨(packedColumn% "boundary-0780.bin" 2), (packedColumn% "boundary-0780.bin" 3)⟩, (packedColumn% "boundary-0780.bin" 4)⟩
def state784 : State := ⟨⟨(packedColumn% "boundary-0784.bin" 0), (packedColumn% "boundary-0784.bin" 1)⟩, ⟨(packedColumn% "boundary-0784.bin" 2), (packedColumn% "boundary-0784.bin" 3)⟩, (packedColumn% "boundary-0784.bin" 4)⟩
def state788 : State := ⟨⟨(packedColumn% "boundary-0788.bin" 0), (packedColumn% "boundary-0788.bin" 1)⟩, ⟨(packedColumn% "boundary-0788.bin" 2), (packedColumn% "boundary-0788.bin" 3)⟩, (packedColumn% "boundary-0788.bin" 4)⟩
def state792 : State := ⟨⟨(packedColumn% "boundary-0792.bin" 0), (packedColumn% "boundary-0792.bin" 1)⟩, ⟨(packedColumn% "boundary-0792.bin" 2), (packedColumn% "boundary-0792.bin" 3)⟩, (packedColumn% "boundary-0792.bin" 4)⟩
def state796 : State := ⟨⟨(packedColumn% "boundary-0796.bin" 0), (packedColumn% "boundary-0796.bin" 1)⟩, ⟨(packedColumn% "boundary-0796.bin" 2), (packedColumn% "boundary-0796.bin" 3)⟩, (packedColumn% "boundary-0796.bin" 4)⟩
def state800 : State := ⟨⟨(packedColumn% "boundary-0800.bin" 0), (packedColumn% "boundary-0800.bin" 1)⟩, ⟨(packedColumn% "boundary-0800.bin" 2), (packedColumn% "boundary-0800.bin" 3)⟩, (packedColumn% "boundary-0800.bin" 4)⟩
def initial : State := state768
def terminal : State := state800

theorem segment768To772 :
    stoppedRun 768 state768 4 = some state772 :=
  stoppedBatch%

theorem prefixTo772 :
    stoppedRun 768 initial 4 = some state772 :=
  segment768To772

theorem segment772To776 :
    stoppedRun 772 state772 4 = some state776 :=
  stoppedBatch%

theorem prefixTo776 :
    stoppedRun 768 initial 8 = some state776 :=
  stoppedRun_join (start:=768) (m:=4) (n:=4)
    prefixTo772 segment772To776

theorem segment776To780 :
    stoppedRun 776 state776 4 = some state780 :=
  stoppedBatch%

theorem prefixTo780 :
    stoppedRun 768 initial 12 = some state780 :=
  stoppedRun_join (start:=768) (m:=8) (n:=4)
    prefixTo776 segment776To780

theorem segment780To784 :
    stoppedRun 780 state780 4 = some state784 :=
  stoppedBatch%

theorem prefixTo784 :
    stoppedRun 768 initial 16 = some state784 :=
  stoppedRun_join (start:=768) (m:=12) (n:=4)
    prefixTo780 segment780To784

theorem segment784To788 :
    stoppedRun 784 state784 4 = some state788 :=
  stoppedBatch%

theorem prefixTo788 :
    stoppedRun 768 initial 20 = some state788 :=
  stoppedRun_join (start:=768) (m:=16) (n:=4)
    prefixTo784 segment784To788

theorem segment788To792 :
    stoppedRun 788 state788 4 = some state792 :=
  stoppedBatch%

theorem prefixTo792 :
    stoppedRun 768 initial 24 = some state792 :=
  stoppedRun_join (start:=768) (m:=20) (n:=4)
    prefixTo788 segment788To792

theorem segment792To796 :
    stoppedRun 792 state792 4 = some state796 :=
  stoppedBatch%

theorem prefixTo796 :
    stoppedRun 768 initial 28 = some state796 :=
  stoppedRun_join (start:=768) (m:=24) (n:=4)
    prefixTo792 segment792To796

theorem segment796To800 :
    stoppedRun 796 state796 4 = some state800 :=
  stoppedBatch%

theorem prefixTo800 :
    stoppedRun 768 initial 32 = some state800 :=
  stoppedRun_join (start:=768) (m:=28) (n:=4)
    prefixTo796 segment796To800

theorem checked : stoppedRun 768 initial 32 = some terminal :=
  prefixTo800

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace768To800
