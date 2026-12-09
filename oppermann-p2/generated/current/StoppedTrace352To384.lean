import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace352To384

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state352 : State := ⟨⟨(packedColumn% "boundary-0352.bin" 0), (packedColumn% "boundary-0352.bin" 1)⟩, ⟨(packedColumn% "boundary-0352.bin" 2), (packedColumn% "boundary-0352.bin" 3)⟩, (packedColumn% "boundary-0352.bin" 4)⟩
def state356 : State := ⟨⟨(packedColumn% "boundary-0356.bin" 0), (packedColumn% "boundary-0356.bin" 1)⟩, ⟨(packedColumn% "boundary-0356.bin" 2), (packedColumn% "boundary-0356.bin" 3)⟩, (packedColumn% "boundary-0356.bin" 4)⟩
def state360 : State := ⟨⟨(packedColumn% "boundary-0360.bin" 0), (packedColumn% "boundary-0360.bin" 1)⟩, ⟨(packedColumn% "boundary-0360.bin" 2), (packedColumn% "boundary-0360.bin" 3)⟩, (packedColumn% "boundary-0360.bin" 4)⟩
def state364 : State := ⟨⟨(packedColumn% "boundary-0364.bin" 0), (packedColumn% "boundary-0364.bin" 1)⟩, ⟨(packedColumn% "boundary-0364.bin" 2), (packedColumn% "boundary-0364.bin" 3)⟩, (packedColumn% "boundary-0364.bin" 4)⟩
def state368 : State := ⟨⟨(packedColumn% "boundary-0368.bin" 0), (packedColumn% "boundary-0368.bin" 1)⟩, ⟨(packedColumn% "boundary-0368.bin" 2), (packedColumn% "boundary-0368.bin" 3)⟩, (packedColumn% "boundary-0368.bin" 4)⟩
def state372 : State := ⟨⟨(packedColumn% "boundary-0372.bin" 0), (packedColumn% "boundary-0372.bin" 1)⟩, ⟨(packedColumn% "boundary-0372.bin" 2), (packedColumn% "boundary-0372.bin" 3)⟩, (packedColumn% "boundary-0372.bin" 4)⟩
def state376 : State := ⟨⟨(packedColumn% "boundary-0376.bin" 0), (packedColumn% "boundary-0376.bin" 1)⟩, ⟨(packedColumn% "boundary-0376.bin" 2), (packedColumn% "boundary-0376.bin" 3)⟩, (packedColumn% "boundary-0376.bin" 4)⟩
def state380 : State := ⟨⟨(packedColumn% "boundary-0380.bin" 0), (packedColumn% "boundary-0380.bin" 1)⟩, ⟨(packedColumn% "boundary-0380.bin" 2), (packedColumn% "boundary-0380.bin" 3)⟩, (packedColumn% "boundary-0380.bin" 4)⟩
def state384 : State := ⟨⟨(packedColumn% "boundary-0384.bin" 0), (packedColumn% "boundary-0384.bin" 1)⟩, ⟨(packedColumn% "boundary-0384.bin" 2), (packedColumn% "boundary-0384.bin" 3)⟩, (packedColumn% "boundary-0384.bin" 4)⟩
def initial : State := state352
def terminal : State := state384

theorem segment352To356 :
    stoppedRun 352 state352 4 = some state356 :=
  stoppedBatch%

theorem prefixTo356 :
    stoppedRun 352 initial 4 = some state356 :=
  segment352To356

theorem segment356To360 :
    stoppedRun 356 state356 4 = some state360 :=
  stoppedBatch%

theorem prefixTo360 :
    stoppedRun 352 initial 8 = some state360 :=
  stoppedRun_join (start:=352) (m:=4) (n:=4)
    prefixTo356 segment356To360

theorem segment360To364 :
    stoppedRun 360 state360 4 = some state364 :=
  stoppedBatch%

theorem prefixTo364 :
    stoppedRun 352 initial 12 = some state364 :=
  stoppedRun_join (start:=352) (m:=8) (n:=4)
    prefixTo360 segment360To364

theorem segment364To368 :
    stoppedRun 364 state364 4 = some state368 :=
  stoppedBatch%

theorem prefixTo368 :
    stoppedRun 352 initial 16 = some state368 :=
  stoppedRun_join (start:=352) (m:=12) (n:=4)
    prefixTo364 segment364To368

theorem segment368To372 :
    stoppedRun 368 state368 4 = some state372 :=
  stoppedBatch%

theorem prefixTo372 :
    stoppedRun 352 initial 20 = some state372 :=
  stoppedRun_join (start:=352) (m:=16) (n:=4)
    prefixTo368 segment368To372

theorem segment372To376 :
    stoppedRun 372 state372 4 = some state376 :=
  stoppedBatch%

theorem prefixTo376 :
    stoppedRun 352 initial 24 = some state376 :=
  stoppedRun_join (start:=352) (m:=20) (n:=4)
    prefixTo372 segment372To376

theorem segment376To380 :
    stoppedRun 376 state376 4 = some state380 :=
  stoppedBatch%

theorem prefixTo380 :
    stoppedRun 352 initial 28 = some state380 :=
  stoppedRun_join (start:=352) (m:=24) (n:=4)
    prefixTo376 segment376To380

theorem segment380To384 :
    stoppedRun 380 state380 4 = some state384 :=
  stoppedBatch%

theorem prefixTo384 :
    stoppedRun 352 initial 32 = some state384 :=
  stoppedRun_join (start:=352) (m:=28) (n:=4)
    prefixTo380 segment380To384

theorem checked : stoppedRun 352 initial 32 = some terminal :=
  prefixTo384

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace352To384
