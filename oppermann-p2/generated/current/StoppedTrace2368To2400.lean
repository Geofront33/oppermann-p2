import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2368To2400

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2368 : State := ⟨⟨(packedColumn% "boundary-2368.bin" 0), (packedColumn% "boundary-2368.bin" 1)⟩, ⟨(packedColumn% "boundary-2368.bin" 2), (packedColumn% "boundary-2368.bin" 3)⟩, (packedColumn% "boundary-2368.bin" 4)⟩
def state2372 : State := ⟨⟨(packedColumn% "boundary-2372.bin" 0), (packedColumn% "boundary-2372.bin" 1)⟩, ⟨(packedColumn% "boundary-2372.bin" 2), (packedColumn% "boundary-2372.bin" 3)⟩, (packedColumn% "boundary-2372.bin" 4)⟩
def state2376 : State := ⟨⟨(packedColumn% "boundary-2376.bin" 0), (packedColumn% "boundary-2376.bin" 1)⟩, ⟨(packedColumn% "boundary-2376.bin" 2), (packedColumn% "boundary-2376.bin" 3)⟩, (packedColumn% "boundary-2376.bin" 4)⟩
def state2380 : State := ⟨⟨(packedColumn% "boundary-2380.bin" 0), (packedColumn% "boundary-2380.bin" 1)⟩, ⟨(packedColumn% "boundary-2380.bin" 2), (packedColumn% "boundary-2380.bin" 3)⟩, (packedColumn% "boundary-2380.bin" 4)⟩
def state2384 : State := ⟨⟨(packedColumn% "boundary-2384.bin" 0), (packedColumn% "boundary-2384.bin" 1)⟩, ⟨(packedColumn% "boundary-2384.bin" 2), (packedColumn% "boundary-2384.bin" 3)⟩, (packedColumn% "boundary-2384.bin" 4)⟩
def state2388 : State := ⟨⟨(packedColumn% "boundary-2388.bin" 0), (packedColumn% "boundary-2388.bin" 1)⟩, ⟨(packedColumn% "boundary-2388.bin" 2), (packedColumn% "boundary-2388.bin" 3)⟩, (packedColumn% "boundary-2388.bin" 4)⟩
def state2392 : State := ⟨⟨(packedColumn% "boundary-2392.bin" 0), (packedColumn% "boundary-2392.bin" 1)⟩, ⟨(packedColumn% "boundary-2392.bin" 2), (packedColumn% "boundary-2392.bin" 3)⟩, (packedColumn% "boundary-2392.bin" 4)⟩
def state2396 : State := ⟨⟨(packedColumn% "boundary-2396.bin" 0), (packedColumn% "boundary-2396.bin" 1)⟩, ⟨(packedColumn% "boundary-2396.bin" 2), (packedColumn% "boundary-2396.bin" 3)⟩, (packedColumn% "boundary-2396.bin" 4)⟩
def state2400 : State := ⟨⟨(packedColumn% "boundary-2400.bin" 0), (packedColumn% "boundary-2400.bin" 1)⟩, ⟨(packedColumn% "boundary-2400.bin" 2), (packedColumn% "boundary-2400.bin" 3)⟩, (packedColumn% "boundary-2400.bin" 4)⟩
def initial : State := state2368
def terminal : State := state2400

theorem segment2368To2372 :
    stoppedRun 2368 state2368 4 = some state2372 :=
  stoppedBatch%

theorem prefixTo2372 :
    stoppedRun 2368 initial 4 = some state2372 :=
  segment2368To2372

theorem segment2372To2376 :
    stoppedRun 2372 state2372 4 = some state2376 :=
  stoppedBatch%

theorem prefixTo2376 :
    stoppedRun 2368 initial 8 = some state2376 :=
  stoppedRun_join (start:=2368) (m:=4) (n:=4)
    prefixTo2372 segment2372To2376

theorem segment2376To2380 :
    stoppedRun 2376 state2376 4 = some state2380 :=
  stoppedBatch%

theorem prefixTo2380 :
    stoppedRun 2368 initial 12 = some state2380 :=
  stoppedRun_join (start:=2368) (m:=8) (n:=4)
    prefixTo2376 segment2376To2380

theorem segment2380To2384 :
    stoppedRun 2380 state2380 4 = some state2384 :=
  stoppedBatch%

theorem prefixTo2384 :
    stoppedRun 2368 initial 16 = some state2384 :=
  stoppedRun_join (start:=2368) (m:=12) (n:=4)
    prefixTo2380 segment2380To2384

theorem segment2384To2388 :
    stoppedRun 2384 state2384 4 = some state2388 :=
  stoppedBatch%

theorem prefixTo2388 :
    stoppedRun 2368 initial 20 = some state2388 :=
  stoppedRun_join (start:=2368) (m:=16) (n:=4)
    prefixTo2384 segment2384To2388

theorem segment2388To2392 :
    stoppedRun 2388 state2388 4 = some state2392 :=
  stoppedBatch%

theorem prefixTo2392 :
    stoppedRun 2368 initial 24 = some state2392 :=
  stoppedRun_join (start:=2368) (m:=20) (n:=4)
    prefixTo2388 segment2388To2392

theorem segment2392To2396 :
    stoppedRun 2392 state2392 4 = some state2396 :=
  stoppedBatch%

theorem prefixTo2396 :
    stoppedRun 2368 initial 28 = some state2396 :=
  stoppedRun_join (start:=2368) (m:=24) (n:=4)
    prefixTo2392 segment2392To2396

theorem segment2396To2400 :
    stoppedRun 2396 state2396 4 = some state2400 :=
  stoppedBatch%

theorem prefixTo2400 :
    stoppedRun 2368 initial 32 = some state2400 :=
  stoppedRun_join (start:=2368) (m:=28) (n:=4)
    prefixTo2396 segment2396To2400

theorem checked : stoppedRun 2368 initial 32 = some terminal :=
  prefixTo2400

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2368To2400
