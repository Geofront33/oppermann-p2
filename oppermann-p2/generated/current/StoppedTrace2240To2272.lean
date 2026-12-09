import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2240To2272

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2240 : State := ⟨⟨(packedColumn% "boundary-2240.bin" 0), (packedColumn% "boundary-2240.bin" 1)⟩, ⟨(packedColumn% "boundary-2240.bin" 2), (packedColumn% "boundary-2240.bin" 3)⟩, (packedColumn% "boundary-2240.bin" 4)⟩
def state2244 : State := ⟨⟨(packedColumn% "boundary-2244.bin" 0), (packedColumn% "boundary-2244.bin" 1)⟩, ⟨(packedColumn% "boundary-2244.bin" 2), (packedColumn% "boundary-2244.bin" 3)⟩, (packedColumn% "boundary-2244.bin" 4)⟩
def state2248 : State := ⟨⟨(packedColumn% "boundary-2248.bin" 0), (packedColumn% "boundary-2248.bin" 1)⟩, ⟨(packedColumn% "boundary-2248.bin" 2), (packedColumn% "boundary-2248.bin" 3)⟩, (packedColumn% "boundary-2248.bin" 4)⟩
def state2252 : State := ⟨⟨(packedColumn% "boundary-2252.bin" 0), (packedColumn% "boundary-2252.bin" 1)⟩, ⟨(packedColumn% "boundary-2252.bin" 2), (packedColumn% "boundary-2252.bin" 3)⟩, (packedColumn% "boundary-2252.bin" 4)⟩
def state2256 : State := ⟨⟨(packedColumn% "boundary-2256.bin" 0), (packedColumn% "boundary-2256.bin" 1)⟩, ⟨(packedColumn% "boundary-2256.bin" 2), (packedColumn% "boundary-2256.bin" 3)⟩, (packedColumn% "boundary-2256.bin" 4)⟩
def state2260 : State := ⟨⟨(packedColumn% "boundary-2260.bin" 0), (packedColumn% "boundary-2260.bin" 1)⟩, ⟨(packedColumn% "boundary-2260.bin" 2), (packedColumn% "boundary-2260.bin" 3)⟩, (packedColumn% "boundary-2260.bin" 4)⟩
def state2264 : State := ⟨⟨(packedColumn% "boundary-2264.bin" 0), (packedColumn% "boundary-2264.bin" 1)⟩, ⟨(packedColumn% "boundary-2264.bin" 2), (packedColumn% "boundary-2264.bin" 3)⟩, (packedColumn% "boundary-2264.bin" 4)⟩
def state2268 : State := ⟨⟨(packedColumn% "boundary-2268.bin" 0), (packedColumn% "boundary-2268.bin" 1)⟩, ⟨(packedColumn% "boundary-2268.bin" 2), (packedColumn% "boundary-2268.bin" 3)⟩, (packedColumn% "boundary-2268.bin" 4)⟩
def state2272 : State := ⟨⟨(packedColumn% "boundary-2272.bin" 0), (packedColumn% "boundary-2272.bin" 1)⟩, ⟨(packedColumn% "boundary-2272.bin" 2), (packedColumn% "boundary-2272.bin" 3)⟩, (packedColumn% "boundary-2272.bin" 4)⟩
def initial : State := state2240
def terminal : State := state2272

theorem segment2240To2244 :
    stoppedRun 2240 state2240 4 = some state2244 :=
  stoppedBatch%

theorem prefixTo2244 :
    stoppedRun 2240 initial 4 = some state2244 :=
  segment2240To2244

theorem segment2244To2248 :
    stoppedRun 2244 state2244 4 = some state2248 :=
  stoppedBatch%

theorem prefixTo2248 :
    stoppedRun 2240 initial 8 = some state2248 :=
  stoppedRun_join (start:=2240) (m:=4) (n:=4)
    prefixTo2244 segment2244To2248

theorem segment2248To2252 :
    stoppedRun 2248 state2248 4 = some state2252 :=
  stoppedBatch%

theorem prefixTo2252 :
    stoppedRun 2240 initial 12 = some state2252 :=
  stoppedRun_join (start:=2240) (m:=8) (n:=4)
    prefixTo2248 segment2248To2252

theorem segment2252To2256 :
    stoppedRun 2252 state2252 4 = some state2256 :=
  stoppedBatch%

theorem prefixTo2256 :
    stoppedRun 2240 initial 16 = some state2256 :=
  stoppedRun_join (start:=2240) (m:=12) (n:=4)
    prefixTo2252 segment2252To2256

theorem segment2256To2260 :
    stoppedRun 2256 state2256 4 = some state2260 :=
  stoppedBatch%

theorem prefixTo2260 :
    stoppedRun 2240 initial 20 = some state2260 :=
  stoppedRun_join (start:=2240) (m:=16) (n:=4)
    prefixTo2256 segment2256To2260

theorem segment2260To2264 :
    stoppedRun 2260 state2260 4 = some state2264 :=
  stoppedBatch%

theorem prefixTo2264 :
    stoppedRun 2240 initial 24 = some state2264 :=
  stoppedRun_join (start:=2240) (m:=20) (n:=4)
    prefixTo2260 segment2260To2264

theorem segment2264To2268 :
    stoppedRun 2264 state2264 4 = some state2268 :=
  stoppedBatch%

theorem prefixTo2268 :
    stoppedRun 2240 initial 28 = some state2268 :=
  stoppedRun_join (start:=2240) (m:=24) (n:=4)
    prefixTo2264 segment2264To2268

theorem segment2268To2272 :
    stoppedRun 2268 state2268 4 = some state2272 :=
  stoppedBatch%

theorem prefixTo2272 :
    stoppedRun 2240 initial 32 = some state2272 :=
  stoppedRun_join (start:=2240) (m:=28) (n:=4)
    prefixTo2268 segment2268To2272

theorem checked : stoppedRun 2240 initial 32 = some terminal :=
  prefixTo2272

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2240To2272
