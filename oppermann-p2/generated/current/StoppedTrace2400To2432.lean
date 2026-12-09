import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2400To2432

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2400 : State := ⟨⟨(packedColumn% "boundary-2400.bin" 0), (packedColumn% "boundary-2400.bin" 1)⟩, ⟨(packedColumn% "boundary-2400.bin" 2), (packedColumn% "boundary-2400.bin" 3)⟩, (packedColumn% "boundary-2400.bin" 4)⟩
def state2404 : State := ⟨⟨(packedColumn% "boundary-2404.bin" 0), (packedColumn% "boundary-2404.bin" 1)⟩, ⟨(packedColumn% "boundary-2404.bin" 2), (packedColumn% "boundary-2404.bin" 3)⟩, (packedColumn% "boundary-2404.bin" 4)⟩
def state2408 : State := ⟨⟨(packedColumn% "boundary-2408.bin" 0), (packedColumn% "boundary-2408.bin" 1)⟩, ⟨(packedColumn% "boundary-2408.bin" 2), (packedColumn% "boundary-2408.bin" 3)⟩, (packedColumn% "boundary-2408.bin" 4)⟩
def state2412 : State := ⟨⟨(packedColumn% "boundary-2412.bin" 0), (packedColumn% "boundary-2412.bin" 1)⟩, ⟨(packedColumn% "boundary-2412.bin" 2), (packedColumn% "boundary-2412.bin" 3)⟩, (packedColumn% "boundary-2412.bin" 4)⟩
def state2416 : State := ⟨⟨(packedColumn% "boundary-2416.bin" 0), (packedColumn% "boundary-2416.bin" 1)⟩, ⟨(packedColumn% "boundary-2416.bin" 2), (packedColumn% "boundary-2416.bin" 3)⟩, (packedColumn% "boundary-2416.bin" 4)⟩
def state2420 : State := ⟨⟨(packedColumn% "boundary-2420.bin" 0), (packedColumn% "boundary-2420.bin" 1)⟩, ⟨(packedColumn% "boundary-2420.bin" 2), (packedColumn% "boundary-2420.bin" 3)⟩, (packedColumn% "boundary-2420.bin" 4)⟩
def state2424 : State := ⟨⟨(packedColumn% "boundary-2424.bin" 0), (packedColumn% "boundary-2424.bin" 1)⟩, ⟨(packedColumn% "boundary-2424.bin" 2), (packedColumn% "boundary-2424.bin" 3)⟩, (packedColumn% "boundary-2424.bin" 4)⟩
def state2428 : State := ⟨⟨(packedColumn% "boundary-2428.bin" 0), (packedColumn% "boundary-2428.bin" 1)⟩, ⟨(packedColumn% "boundary-2428.bin" 2), (packedColumn% "boundary-2428.bin" 3)⟩, (packedColumn% "boundary-2428.bin" 4)⟩
def state2432 : State := ⟨⟨(packedColumn% "boundary-2432.bin" 0), (packedColumn% "boundary-2432.bin" 1)⟩, ⟨(packedColumn% "boundary-2432.bin" 2), (packedColumn% "boundary-2432.bin" 3)⟩, (packedColumn% "boundary-2432.bin" 4)⟩
def initial : State := state2400
def terminal : State := state2432

theorem segment2400To2404 :
    stoppedRun 2400 state2400 4 = some state2404 :=
  stoppedBatch%

theorem prefixTo2404 :
    stoppedRun 2400 initial 4 = some state2404 :=
  segment2400To2404

theorem segment2404To2408 :
    stoppedRun 2404 state2404 4 = some state2408 :=
  stoppedBatch%

theorem prefixTo2408 :
    stoppedRun 2400 initial 8 = some state2408 :=
  stoppedRun_join (start:=2400) (m:=4) (n:=4)
    prefixTo2404 segment2404To2408

theorem segment2408To2412 :
    stoppedRun 2408 state2408 4 = some state2412 :=
  stoppedBatch%

theorem prefixTo2412 :
    stoppedRun 2400 initial 12 = some state2412 :=
  stoppedRun_join (start:=2400) (m:=8) (n:=4)
    prefixTo2408 segment2408To2412

theorem segment2412To2416 :
    stoppedRun 2412 state2412 4 = some state2416 :=
  stoppedBatch%

theorem prefixTo2416 :
    stoppedRun 2400 initial 16 = some state2416 :=
  stoppedRun_join (start:=2400) (m:=12) (n:=4)
    prefixTo2412 segment2412To2416

theorem segment2416To2420 :
    stoppedRun 2416 state2416 4 = some state2420 :=
  stoppedBatch%

theorem prefixTo2420 :
    stoppedRun 2400 initial 20 = some state2420 :=
  stoppedRun_join (start:=2400) (m:=16) (n:=4)
    prefixTo2416 segment2416To2420

theorem segment2420To2424 :
    stoppedRun 2420 state2420 4 = some state2424 :=
  stoppedBatch%

theorem prefixTo2424 :
    stoppedRun 2400 initial 24 = some state2424 :=
  stoppedRun_join (start:=2400) (m:=20) (n:=4)
    prefixTo2420 segment2420To2424

theorem segment2424To2428 :
    stoppedRun 2424 state2424 4 = some state2428 :=
  stoppedBatch%

theorem prefixTo2428 :
    stoppedRun 2400 initial 28 = some state2428 :=
  stoppedRun_join (start:=2400) (m:=24) (n:=4)
    prefixTo2424 segment2424To2428

theorem segment2428To2432 :
    stoppedRun 2428 state2428 4 = some state2432 :=
  stoppedBatch%

theorem prefixTo2432 :
    stoppedRun 2400 initial 32 = some state2432 :=
  stoppedRun_join (start:=2400) (m:=28) (n:=4)
    prefixTo2428 segment2428To2432

theorem checked : stoppedRun 2400 initial 32 = some terminal :=
  prefixTo2432

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2400To2432
