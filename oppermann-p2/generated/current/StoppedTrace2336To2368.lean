import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2336To2368

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2336 : State := ⟨⟨(packedColumn% "boundary-2336.bin" 0), (packedColumn% "boundary-2336.bin" 1)⟩, ⟨(packedColumn% "boundary-2336.bin" 2), (packedColumn% "boundary-2336.bin" 3)⟩, (packedColumn% "boundary-2336.bin" 4)⟩
def state2340 : State := ⟨⟨(packedColumn% "boundary-2340.bin" 0), (packedColumn% "boundary-2340.bin" 1)⟩, ⟨(packedColumn% "boundary-2340.bin" 2), (packedColumn% "boundary-2340.bin" 3)⟩, (packedColumn% "boundary-2340.bin" 4)⟩
def state2344 : State := ⟨⟨(packedColumn% "boundary-2344.bin" 0), (packedColumn% "boundary-2344.bin" 1)⟩, ⟨(packedColumn% "boundary-2344.bin" 2), (packedColumn% "boundary-2344.bin" 3)⟩, (packedColumn% "boundary-2344.bin" 4)⟩
def state2348 : State := ⟨⟨(packedColumn% "boundary-2348.bin" 0), (packedColumn% "boundary-2348.bin" 1)⟩, ⟨(packedColumn% "boundary-2348.bin" 2), (packedColumn% "boundary-2348.bin" 3)⟩, (packedColumn% "boundary-2348.bin" 4)⟩
def state2352 : State := ⟨⟨(packedColumn% "boundary-2352.bin" 0), (packedColumn% "boundary-2352.bin" 1)⟩, ⟨(packedColumn% "boundary-2352.bin" 2), (packedColumn% "boundary-2352.bin" 3)⟩, (packedColumn% "boundary-2352.bin" 4)⟩
def state2356 : State := ⟨⟨(packedColumn% "boundary-2356.bin" 0), (packedColumn% "boundary-2356.bin" 1)⟩, ⟨(packedColumn% "boundary-2356.bin" 2), (packedColumn% "boundary-2356.bin" 3)⟩, (packedColumn% "boundary-2356.bin" 4)⟩
def state2360 : State := ⟨⟨(packedColumn% "boundary-2360.bin" 0), (packedColumn% "boundary-2360.bin" 1)⟩, ⟨(packedColumn% "boundary-2360.bin" 2), (packedColumn% "boundary-2360.bin" 3)⟩, (packedColumn% "boundary-2360.bin" 4)⟩
def state2364 : State := ⟨⟨(packedColumn% "boundary-2364.bin" 0), (packedColumn% "boundary-2364.bin" 1)⟩, ⟨(packedColumn% "boundary-2364.bin" 2), (packedColumn% "boundary-2364.bin" 3)⟩, (packedColumn% "boundary-2364.bin" 4)⟩
def state2368 : State := ⟨⟨(packedColumn% "boundary-2368.bin" 0), (packedColumn% "boundary-2368.bin" 1)⟩, ⟨(packedColumn% "boundary-2368.bin" 2), (packedColumn% "boundary-2368.bin" 3)⟩, (packedColumn% "boundary-2368.bin" 4)⟩
def initial : State := state2336
def terminal : State := state2368

theorem segment2336To2340 :
    stoppedRun 2336 state2336 4 = some state2340 :=
  stoppedBatch%

theorem prefixTo2340 :
    stoppedRun 2336 initial 4 = some state2340 :=
  segment2336To2340

theorem segment2340To2344 :
    stoppedRun 2340 state2340 4 = some state2344 :=
  stoppedBatch%

theorem prefixTo2344 :
    stoppedRun 2336 initial 8 = some state2344 :=
  stoppedRun_join (start:=2336) (m:=4) (n:=4)
    prefixTo2340 segment2340To2344

theorem segment2344To2348 :
    stoppedRun 2344 state2344 4 = some state2348 :=
  stoppedBatch%

theorem prefixTo2348 :
    stoppedRun 2336 initial 12 = some state2348 :=
  stoppedRun_join (start:=2336) (m:=8) (n:=4)
    prefixTo2344 segment2344To2348

theorem segment2348To2352 :
    stoppedRun 2348 state2348 4 = some state2352 :=
  stoppedBatch%

theorem prefixTo2352 :
    stoppedRun 2336 initial 16 = some state2352 :=
  stoppedRun_join (start:=2336) (m:=12) (n:=4)
    prefixTo2348 segment2348To2352

theorem segment2352To2356 :
    stoppedRun 2352 state2352 4 = some state2356 :=
  stoppedBatch%

theorem prefixTo2356 :
    stoppedRun 2336 initial 20 = some state2356 :=
  stoppedRun_join (start:=2336) (m:=16) (n:=4)
    prefixTo2352 segment2352To2356

theorem segment2356To2360 :
    stoppedRun 2356 state2356 4 = some state2360 :=
  stoppedBatch%

theorem prefixTo2360 :
    stoppedRun 2336 initial 24 = some state2360 :=
  stoppedRun_join (start:=2336) (m:=20) (n:=4)
    prefixTo2356 segment2356To2360

theorem segment2360To2364 :
    stoppedRun 2360 state2360 4 = some state2364 :=
  stoppedBatch%

theorem prefixTo2364 :
    stoppedRun 2336 initial 28 = some state2364 :=
  stoppedRun_join (start:=2336) (m:=24) (n:=4)
    prefixTo2360 segment2360To2364

theorem segment2364To2368 :
    stoppedRun 2364 state2364 4 = some state2368 :=
  stoppedBatch%

theorem prefixTo2368 :
    stoppedRun 2336 initial 32 = some state2368 :=
  stoppedRun_join (start:=2336) (m:=28) (n:=4)
    prefixTo2364 segment2364To2368

theorem checked : stoppedRun 2336 initial 32 = some terminal :=
  prefixTo2368

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2336To2368
