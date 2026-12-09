import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2208To2240

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2208 : State := ⟨⟨(packedColumn% "boundary-2208.bin" 0), (packedColumn% "boundary-2208.bin" 1)⟩, ⟨(packedColumn% "boundary-2208.bin" 2), (packedColumn% "boundary-2208.bin" 3)⟩, (packedColumn% "boundary-2208.bin" 4)⟩
def state2212 : State := ⟨⟨(packedColumn% "boundary-2212.bin" 0), (packedColumn% "boundary-2212.bin" 1)⟩, ⟨(packedColumn% "boundary-2212.bin" 2), (packedColumn% "boundary-2212.bin" 3)⟩, (packedColumn% "boundary-2212.bin" 4)⟩
def state2216 : State := ⟨⟨(packedColumn% "boundary-2216.bin" 0), (packedColumn% "boundary-2216.bin" 1)⟩, ⟨(packedColumn% "boundary-2216.bin" 2), (packedColumn% "boundary-2216.bin" 3)⟩, (packedColumn% "boundary-2216.bin" 4)⟩
def state2220 : State := ⟨⟨(packedColumn% "boundary-2220.bin" 0), (packedColumn% "boundary-2220.bin" 1)⟩, ⟨(packedColumn% "boundary-2220.bin" 2), (packedColumn% "boundary-2220.bin" 3)⟩, (packedColumn% "boundary-2220.bin" 4)⟩
def state2224 : State := ⟨⟨(packedColumn% "boundary-2224.bin" 0), (packedColumn% "boundary-2224.bin" 1)⟩, ⟨(packedColumn% "boundary-2224.bin" 2), (packedColumn% "boundary-2224.bin" 3)⟩, (packedColumn% "boundary-2224.bin" 4)⟩
def state2228 : State := ⟨⟨(packedColumn% "boundary-2228.bin" 0), (packedColumn% "boundary-2228.bin" 1)⟩, ⟨(packedColumn% "boundary-2228.bin" 2), (packedColumn% "boundary-2228.bin" 3)⟩, (packedColumn% "boundary-2228.bin" 4)⟩
def state2232 : State := ⟨⟨(packedColumn% "boundary-2232.bin" 0), (packedColumn% "boundary-2232.bin" 1)⟩, ⟨(packedColumn% "boundary-2232.bin" 2), (packedColumn% "boundary-2232.bin" 3)⟩, (packedColumn% "boundary-2232.bin" 4)⟩
def state2236 : State := ⟨⟨(packedColumn% "boundary-2236.bin" 0), (packedColumn% "boundary-2236.bin" 1)⟩, ⟨(packedColumn% "boundary-2236.bin" 2), (packedColumn% "boundary-2236.bin" 3)⟩, (packedColumn% "boundary-2236.bin" 4)⟩
def state2240 : State := ⟨⟨(packedColumn% "boundary-2240.bin" 0), (packedColumn% "boundary-2240.bin" 1)⟩, ⟨(packedColumn% "boundary-2240.bin" 2), (packedColumn% "boundary-2240.bin" 3)⟩, (packedColumn% "boundary-2240.bin" 4)⟩
def initial : State := state2208
def terminal : State := state2240

theorem segment2208To2212 :
    stoppedRun 2208 state2208 4 = some state2212 :=
  stoppedBatch%

theorem prefixTo2212 :
    stoppedRun 2208 initial 4 = some state2212 :=
  segment2208To2212

theorem segment2212To2216 :
    stoppedRun 2212 state2212 4 = some state2216 :=
  stoppedBatch%

theorem prefixTo2216 :
    stoppedRun 2208 initial 8 = some state2216 :=
  stoppedRun_join (start:=2208) (m:=4) (n:=4)
    prefixTo2212 segment2212To2216

theorem segment2216To2220 :
    stoppedRun 2216 state2216 4 = some state2220 :=
  stoppedBatch%

theorem prefixTo2220 :
    stoppedRun 2208 initial 12 = some state2220 :=
  stoppedRun_join (start:=2208) (m:=8) (n:=4)
    prefixTo2216 segment2216To2220

theorem segment2220To2224 :
    stoppedRun 2220 state2220 4 = some state2224 :=
  stoppedBatch%

theorem prefixTo2224 :
    stoppedRun 2208 initial 16 = some state2224 :=
  stoppedRun_join (start:=2208) (m:=12) (n:=4)
    prefixTo2220 segment2220To2224

theorem segment2224To2228 :
    stoppedRun 2224 state2224 4 = some state2228 :=
  stoppedBatch%

theorem prefixTo2228 :
    stoppedRun 2208 initial 20 = some state2228 :=
  stoppedRun_join (start:=2208) (m:=16) (n:=4)
    prefixTo2224 segment2224To2228

theorem segment2228To2232 :
    stoppedRun 2228 state2228 4 = some state2232 :=
  stoppedBatch%

theorem prefixTo2232 :
    stoppedRun 2208 initial 24 = some state2232 :=
  stoppedRun_join (start:=2208) (m:=20) (n:=4)
    prefixTo2228 segment2228To2232

theorem segment2232To2236 :
    stoppedRun 2232 state2232 4 = some state2236 :=
  stoppedBatch%

theorem prefixTo2236 :
    stoppedRun 2208 initial 28 = some state2236 :=
  stoppedRun_join (start:=2208) (m:=24) (n:=4)
    prefixTo2232 segment2232To2236

theorem segment2236To2240 :
    stoppedRun 2236 state2236 4 = some state2240 :=
  stoppedBatch%

theorem prefixTo2240 :
    stoppedRun 2208 initial 32 = some state2240 :=
  stoppedRun_join (start:=2208) (m:=28) (n:=4)
    prefixTo2236 segment2236To2240

theorem checked : stoppedRun 2208 initial 32 = some terminal :=
  prefixTo2240

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2208To2240
