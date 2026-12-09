import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2272To2304

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2272 : State := ⟨⟨(packedColumn% "boundary-2272.bin" 0), (packedColumn% "boundary-2272.bin" 1)⟩, ⟨(packedColumn% "boundary-2272.bin" 2), (packedColumn% "boundary-2272.bin" 3)⟩, (packedColumn% "boundary-2272.bin" 4)⟩
def state2276 : State := ⟨⟨(packedColumn% "boundary-2276.bin" 0), (packedColumn% "boundary-2276.bin" 1)⟩, ⟨(packedColumn% "boundary-2276.bin" 2), (packedColumn% "boundary-2276.bin" 3)⟩, (packedColumn% "boundary-2276.bin" 4)⟩
def state2280 : State := ⟨⟨(packedColumn% "boundary-2280.bin" 0), (packedColumn% "boundary-2280.bin" 1)⟩, ⟨(packedColumn% "boundary-2280.bin" 2), (packedColumn% "boundary-2280.bin" 3)⟩, (packedColumn% "boundary-2280.bin" 4)⟩
def state2284 : State := ⟨⟨(packedColumn% "boundary-2284.bin" 0), (packedColumn% "boundary-2284.bin" 1)⟩, ⟨(packedColumn% "boundary-2284.bin" 2), (packedColumn% "boundary-2284.bin" 3)⟩, (packedColumn% "boundary-2284.bin" 4)⟩
def state2288 : State := ⟨⟨(packedColumn% "boundary-2288.bin" 0), (packedColumn% "boundary-2288.bin" 1)⟩, ⟨(packedColumn% "boundary-2288.bin" 2), (packedColumn% "boundary-2288.bin" 3)⟩, (packedColumn% "boundary-2288.bin" 4)⟩
def state2292 : State := ⟨⟨(packedColumn% "boundary-2292.bin" 0), (packedColumn% "boundary-2292.bin" 1)⟩, ⟨(packedColumn% "boundary-2292.bin" 2), (packedColumn% "boundary-2292.bin" 3)⟩, (packedColumn% "boundary-2292.bin" 4)⟩
def state2296 : State := ⟨⟨(packedColumn% "boundary-2296.bin" 0), (packedColumn% "boundary-2296.bin" 1)⟩, ⟨(packedColumn% "boundary-2296.bin" 2), (packedColumn% "boundary-2296.bin" 3)⟩, (packedColumn% "boundary-2296.bin" 4)⟩
def state2300 : State := ⟨⟨(packedColumn% "boundary-2300.bin" 0), (packedColumn% "boundary-2300.bin" 1)⟩, ⟨(packedColumn% "boundary-2300.bin" 2), (packedColumn% "boundary-2300.bin" 3)⟩, (packedColumn% "boundary-2300.bin" 4)⟩
def state2304 : State := ⟨⟨(packedColumn% "boundary-2304.bin" 0), (packedColumn% "boundary-2304.bin" 1)⟩, ⟨(packedColumn% "boundary-2304.bin" 2), (packedColumn% "boundary-2304.bin" 3)⟩, (packedColumn% "boundary-2304.bin" 4)⟩
def initial : State := state2272
def terminal : State := state2304

theorem segment2272To2276 :
    stoppedRun 2272 state2272 4 = some state2276 :=
  stoppedBatch%

theorem prefixTo2276 :
    stoppedRun 2272 initial 4 = some state2276 :=
  segment2272To2276

theorem segment2276To2280 :
    stoppedRun 2276 state2276 4 = some state2280 :=
  stoppedBatch%

theorem prefixTo2280 :
    stoppedRun 2272 initial 8 = some state2280 :=
  stoppedRun_join (start:=2272) (m:=4) (n:=4)
    prefixTo2276 segment2276To2280

theorem segment2280To2284 :
    stoppedRun 2280 state2280 4 = some state2284 :=
  stoppedBatch%

theorem prefixTo2284 :
    stoppedRun 2272 initial 12 = some state2284 :=
  stoppedRun_join (start:=2272) (m:=8) (n:=4)
    prefixTo2280 segment2280To2284

theorem segment2284To2288 :
    stoppedRun 2284 state2284 4 = some state2288 :=
  stoppedBatch%

theorem prefixTo2288 :
    stoppedRun 2272 initial 16 = some state2288 :=
  stoppedRun_join (start:=2272) (m:=12) (n:=4)
    prefixTo2284 segment2284To2288

theorem segment2288To2292 :
    stoppedRun 2288 state2288 4 = some state2292 :=
  stoppedBatch%

theorem prefixTo2292 :
    stoppedRun 2272 initial 20 = some state2292 :=
  stoppedRun_join (start:=2272) (m:=16) (n:=4)
    prefixTo2288 segment2288To2292

theorem segment2292To2296 :
    stoppedRun 2292 state2292 4 = some state2296 :=
  stoppedBatch%

theorem prefixTo2296 :
    stoppedRun 2272 initial 24 = some state2296 :=
  stoppedRun_join (start:=2272) (m:=20) (n:=4)
    prefixTo2292 segment2292To2296

theorem segment2296To2300 :
    stoppedRun 2296 state2296 4 = some state2300 :=
  stoppedBatch%

theorem prefixTo2300 :
    stoppedRun 2272 initial 28 = some state2300 :=
  stoppedRun_join (start:=2272) (m:=24) (n:=4)
    prefixTo2296 segment2296To2300

theorem segment2300To2304 :
    stoppedRun 2300 state2300 4 = some state2304 :=
  stoppedBatch%

theorem prefixTo2304 :
    stoppedRun 2272 initial 32 = some state2304 :=
  stoppedRun_join (start:=2272) (m:=28) (n:=4)
    prefixTo2300 segment2300To2304

theorem checked : stoppedRun 2272 initial 32 = some terminal :=
  prefixTo2304

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2272To2304
