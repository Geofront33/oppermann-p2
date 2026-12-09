import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2304To2336

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2304 : State := ⟨⟨(packedColumn% "boundary-2304.bin" 0), (packedColumn% "boundary-2304.bin" 1)⟩, ⟨(packedColumn% "boundary-2304.bin" 2), (packedColumn% "boundary-2304.bin" 3)⟩, (packedColumn% "boundary-2304.bin" 4)⟩
def state2308 : State := ⟨⟨(packedColumn% "boundary-2308.bin" 0), (packedColumn% "boundary-2308.bin" 1)⟩, ⟨(packedColumn% "boundary-2308.bin" 2), (packedColumn% "boundary-2308.bin" 3)⟩, (packedColumn% "boundary-2308.bin" 4)⟩
def state2312 : State := ⟨⟨(packedColumn% "boundary-2312.bin" 0), (packedColumn% "boundary-2312.bin" 1)⟩, ⟨(packedColumn% "boundary-2312.bin" 2), (packedColumn% "boundary-2312.bin" 3)⟩, (packedColumn% "boundary-2312.bin" 4)⟩
def state2316 : State := ⟨⟨(packedColumn% "boundary-2316.bin" 0), (packedColumn% "boundary-2316.bin" 1)⟩, ⟨(packedColumn% "boundary-2316.bin" 2), (packedColumn% "boundary-2316.bin" 3)⟩, (packedColumn% "boundary-2316.bin" 4)⟩
def state2320 : State := ⟨⟨(packedColumn% "boundary-2320.bin" 0), (packedColumn% "boundary-2320.bin" 1)⟩, ⟨(packedColumn% "boundary-2320.bin" 2), (packedColumn% "boundary-2320.bin" 3)⟩, (packedColumn% "boundary-2320.bin" 4)⟩
def state2324 : State := ⟨⟨(packedColumn% "boundary-2324.bin" 0), (packedColumn% "boundary-2324.bin" 1)⟩, ⟨(packedColumn% "boundary-2324.bin" 2), (packedColumn% "boundary-2324.bin" 3)⟩, (packedColumn% "boundary-2324.bin" 4)⟩
def state2328 : State := ⟨⟨(packedColumn% "boundary-2328.bin" 0), (packedColumn% "boundary-2328.bin" 1)⟩, ⟨(packedColumn% "boundary-2328.bin" 2), (packedColumn% "boundary-2328.bin" 3)⟩, (packedColumn% "boundary-2328.bin" 4)⟩
def state2332 : State := ⟨⟨(packedColumn% "boundary-2332.bin" 0), (packedColumn% "boundary-2332.bin" 1)⟩, ⟨(packedColumn% "boundary-2332.bin" 2), (packedColumn% "boundary-2332.bin" 3)⟩, (packedColumn% "boundary-2332.bin" 4)⟩
def state2336 : State := ⟨⟨(packedColumn% "boundary-2336.bin" 0), (packedColumn% "boundary-2336.bin" 1)⟩, ⟨(packedColumn% "boundary-2336.bin" 2), (packedColumn% "boundary-2336.bin" 3)⟩, (packedColumn% "boundary-2336.bin" 4)⟩
def initial : State := state2304
def terminal : State := state2336

theorem segment2304To2308 :
    stoppedRun 2304 state2304 4 = some state2308 :=
  stoppedBatch%

theorem prefixTo2308 :
    stoppedRun 2304 initial 4 = some state2308 :=
  segment2304To2308

theorem segment2308To2312 :
    stoppedRun 2308 state2308 4 = some state2312 :=
  stoppedBatch%

theorem prefixTo2312 :
    stoppedRun 2304 initial 8 = some state2312 :=
  stoppedRun_join (start:=2304) (m:=4) (n:=4)
    prefixTo2308 segment2308To2312

theorem segment2312To2316 :
    stoppedRun 2312 state2312 4 = some state2316 :=
  stoppedBatch%

theorem prefixTo2316 :
    stoppedRun 2304 initial 12 = some state2316 :=
  stoppedRun_join (start:=2304) (m:=8) (n:=4)
    prefixTo2312 segment2312To2316

theorem segment2316To2320 :
    stoppedRun 2316 state2316 4 = some state2320 :=
  stoppedBatch%

theorem prefixTo2320 :
    stoppedRun 2304 initial 16 = some state2320 :=
  stoppedRun_join (start:=2304) (m:=12) (n:=4)
    prefixTo2316 segment2316To2320

theorem segment2320To2324 :
    stoppedRun 2320 state2320 4 = some state2324 :=
  stoppedBatch%

theorem prefixTo2324 :
    stoppedRun 2304 initial 20 = some state2324 :=
  stoppedRun_join (start:=2304) (m:=16) (n:=4)
    prefixTo2320 segment2320To2324

theorem segment2324To2328 :
    stoppedRun 2324 state2324 4 = some state2328 :=
  stoppedBatch%

theorem prefixTo2328 :
    stoppedRun 2304 initial 24 = some state2328 :=
  stoppedRun_join (start:=2304) (m:=20) (n:=4)
    prefixTo2324 segment2324To2328

theorem segment2328To2332 :
    stoppedRun 2328 state2328 4 = some state2332 :=
  stoppedBatch%

theorem prefixTo2332 :
    stoppedRun 2304 initial 28 = some state2332 :=
  stoppedRun_join (start:=2304) (m:=24) (n:=4)
    prefixTo2328 segment2328To2332

theorem segment2332To2336 :
    stoppedRun 2332 state2332 4 = some state2336 :=
  stoppedBatch%

theorem prefixTo2336 :
    stoppedRun 2304 initial 32 = some state2336 :=
  stoppedRun_join (start:=2304) (m:=28) (n:=4)
    prefixTo2332 segment2332To2336

theorem checked : stoppedRun 2304 initial 32 = some terminal :=
  prefixTo2336

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2304To2336
