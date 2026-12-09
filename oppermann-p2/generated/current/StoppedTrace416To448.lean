import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace416To448

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state416 : State := ⟨⟨(packedColumn% "boundary-0416.bin" 0), (packedColumn% "boundary-0416.bin" 1)⟩, ⟨(packedColumn% "boundary-0416.bin" 2), (packedColumn% "boundary-0416.bin" 3)⟩, (packedColumn% "boundary-0416.bin" 4)⟩
def state420 : State := ⟨⟨(packedColumn% "boundary-0420.bin" 0), (packedColumn% "boundary-0420.bin" 1)⟩, ⟨(packedColumn% "boundary-0420.bin" 2), (packedColumn% "boundary-0420.bin" 3)⟩, (packedColumn% "boundary-0420.bin" 4)⟩
def state424 : State := ⟨⟨(packedColumn% "boundary-0424.bin" 0), (packedColumn% "boundary-0424.bin" 1)⟩, ⟨(packedColumn% "boundary-0424.bin" 2), (packedColumn% "boundary-0424.bin" 3)⟩, (packedColumn% "boundary-0424.bin" 4)⟩
def state428 : State := ⟨⟨(packedColumn% "boundary-0428.bin" 0), (packedColumn% "boundary-0428.bin" 1)⟩, ⟨(packedColumn% "boundary-0428.bin" 2), (packedColumn% "boundary-0428.bin" 3)⟩, (packedColumn% "boundary-0428.bin" 4)⟩
def state432 : State := ⟨⟨(packedColumn% "boundary-0432.bin" 0), (packedColumn% "boundary-0432.bin" 1)⟩, ⟨(packedColumn% "boundary-0432.bin" 2), (packedColumn% "boundary-0432.bin" 3)⟩, (packedColumn% "boundary-0432.bin" 4)⟩
def state436 : State := ⟨⟨(packedColumn% "boundary-0436.bin" 0), (packedColumn% "boundary-0436.bin" 1)⟩, ⟨(packedColumn% "boundary-0436.bin" 2), (packedColumn% "boundary-0436.bin" 3)⟩, (packedColumn% "boundary-0436.bin" 4)⟩
def state440 : State := ⟨⟨(packedColumn% "boundary-0440.bin" 0), (packedColumn% "boundary-0440.bin" 1)⟩, ⟨(packedColumn% "boundary-0440.bin" 2), (packedColumn% "boundary-0440.bin" 3)⟩, (packedColumn% "boundary-0440.bin" 4)⟩
def state444 : State := ⟨⟨(packedColumn% "boundary-0444.bin" 0), (packedColumn% "boundary-0444.bin" 1)⟩, ⟨(packedColumn% "boundary-0444.bin" 2), (packedColumn% "boundary-0444.bin" 3)⟩, (packedColumn% "boundary-0444.bin" 4)⟩
def state448 : State := ⟨⟨(packedColumn% "boundary-0448.bin" 0), (packedColumn% "boundary-0448.bin" 1)⟩, ⟨(packedColumn% "boundary-0448.bin" 2), (packedColumn% "boundary-0448.bin" 3)⟩, (packedColumn% "boundary-0448.bin" 4)⟩
def initial : State := state416
def terminal : State := state448

theorem segment416To420 :
    stoppedRun 416 state416 4 = some state420 :=
  stoppedBatch%

theorem prefixTo420 :
    stoppedRun 416 initial 4 = some state420 :=
  segment416To420

theorem segment420To424 :
    stoppedRun 420 state420 4 = some state424 :=
  stoppedBatch%

theorem prefixTo424 :
    stoppedRun 416 initial 8 = some state424 :=
  stoppedRun_join (start:=416) (m:=4) (n:=4)
    prefixTo420 segment420To424

theorem segment424To428 :
    stoppedRun 424 state424 4 = some state428 :=
  stoppedBatch%

theorem prefixTo428 :
    stoppedRun 416 initial 12 = some state428 :=
  stoppedRun_join (start:=416) (m:=8) (n:=4)
    prefixTo424 segment424To428

theorem segment428To432 :
    stoppedRun 428 state428 4 = some state432 :=
  stoppedBatch%

theorem prefixTo432 :
    stoppedRun 416 initial 16 = some state432 :=
  stoppedRun_join (start:=416) (m:=12) (n:=4)
    prefixTo428 segment428To432

theorem segment432To436 :
    stoppedRun 432 state432 4 = some state436 :=
  stoppedBatch%

theorem prefixTo436 :
    stoppedRun 416 initial 20 = some state436 :=
  stoppedRun_join (start:=416) (m:=16) (n:=4)
    prefixTo432 segment432To436

theorem segment436To440 :
    stoppedRun 436 state436 4 = some state440 :=
  stoppedBatch%

theorem prefixTo440 :
    stoppedRun 416 initial 24 = some state440 :=
  stoppedRun_join (start:=416) (m:=20) (n:=4)
    prefixTo436 segment436To440

theorem segment440To444 :
    stoppedRun 440 state440 4 = some state444 :=
  stoppedBatch%

theorem prefixTo444 :
    stoppedRun 416 initial 28 = some state444 :=
  stoppedRun_join (start:=416) (m:=24) (n:=4)
    prefixTo440 segment440To444

theorem segment444To448 :
    stoppedRun 444 state444 4 = some state448 :=
  stoppedBatch%

theorem prefixTo448 :
    stoppedRun 416 initial 32 = some state448 :=
  stoppedRun_join (start:=416) (m:=28) (n:=4)
    prefixTo444 segment444To448

theorem checked : stoppedRun 416 initial 32 = some terminal :=
  prefixTo448

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace416To448
