import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2112To2144

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2112 : State := ⟨⟨(packedColumn% "boundary-2112.bin" 0), (packedColumn% "boundary-2112.bin" 1)⟩, ⟨(packedColumn% "boundary-2112.bin" 2), (packedColumn% "boundary-2112.bin" 3)⟩, (packedColumn% "boundary-2112.bin" 4)⟩
def state2116 : State := ⟨⟨(packedColumn% "boundary-2116.bin" 0), (packedColumn% "boundary-2116.bin" 1)⟩, ⟨(packedColumn% "boundary-2116.bin" 2), (packedColumn% "boundary-2116.bin" 3)⟩, (packedColumn% "boundary-2116.bin" 4)⟩
def state2120 : State := ⟨⟨(packedColumn% "boundary-2120.bin" 0), (packedColumn% "boundary-2120.bin" 1)⟩, ⟨(packedColumn% "boundary-2120.bin" 2), (packedColumn% "boundary-2120.bin" 3)⟩, (packedColumn% "boundary-2120.bin" 4)⟩
def state2124 : State := ⟨⟨(packedColumn% "boundary-2124.bin" 0), (packedColumn% "boundary-2124.bin" 1)⟩, ⟨(packedColumn% "boundary-2124.bin" 2), (packedColumn% "boundary-2124.bin" 3)⟩, (packedColumn% "boundary-2124.bin" 4)⟩
def state2128 : State := ⟨⟨(packedColumn% "boundary-2128.bin" 0), (packedColumn% "boundary-2128.bin" 1)⟩, ⟨(packedColumn% "boundary-2128.bin" 2), (packedColumn% "boundary-2128.bin" 3)⟩, (packedColumn% "boundary-2128.bin" 4)⟩
def state2132 : State := ⟨⟨(packedColumn% "boundary-2132.bin" 0), (packedColumn% "boundary-2132.bin" 1)⟩, ⟨(packedColumn% "boundary-2132.bin" 2), (packedColumn% "boundary-2132.bin" 3)⟩, (packedColumn% "boundary-2132.bin" 4)⟩
def state2136 : State := ⟨⟨(packedColumn% "boundary-2136.bin" 0), (packedColumn% "boundary-2136.bin" 1)⟩, ⟨(packedColumn% "boundary-2136.bin" 2), (packedColumn% "boundary-2136.bin" 3)⟩, (packedColumn% "boundary-2136.bin" 4)⟩
def state2140 : State := ⟨⟨(packedColumn% "boundary-2140.bin" 0), (packedColumn% "boundary-2140.bin" 1)⟩, ⟨(packedColumn% "boundary-2140.bin" 2), (packedColumn% "boundary-2140.bin" 3)⟩, (packedColumn% "boundary-2140.bin" 4)⟩
def state2144 : State := ⟨⟨(packedColumn% "boundary-2144.bin" 0), (packedColumn% "boundary-2144.bin" 1)⟩, ⟨(packedColumn% "boundary-2144.bin" 2), (packedColumn% "boundary-2144.bin" 3)⟩, (packedColumn% "boundary-2144.bin" 4)⟩
def initial : State := state2112
def terminal : State := state2144

theorem segment2112To2116 :
    stoppedRun 2112 state2112 4 = some state2116 :=
  stoppedBatch%

theorem prefixTo2116 :
    stoppedRun 2112 initial 4 = some state2116 :=
  segment2112To2116

theorem segment2116To2120 :
    stoppedRun 2116 state2116 4 = some state2120 :=
  stoppedBatch%

theorem prefixTo2120 :
    stoppedRun 2112 initial 8 = some state2120 :=
  stoppedRun_join (start:=2112) (m:=4) (n:=4)
    prefixTo2116 segment2116To2120

theorem segment2120To2124 :
    stoppedRun 2120 state2120 4 = some state2124 :=
  stoppedBatch%

theorem prefixTo2124 :
    stoppedRun 2112 initial 12 = some state2124 :=
  stoppedRun_join (start:=2112) (m:=8) (n:=4)
    prefixTo2120 segment2120To2124

theorem segment2124To2128 :
    stoppedRun 2124 state2124 4 = some state2128 :=
  stoppedBatch%

theorem prefixTo2128 :
    stoppedRun 2112 initial 16 = some state2128 :=
  stoppedRun_join (start:=2112) (m:=12) (n:=4)
    prefixTo2124 segment2124To2128

theorem segment2128To2132 :
    stoppedRun 2128 state2128 4 = some state2132 :=
  stoppedBatch%

theorem prefixTo2132 :
    stoppedRun 2112 initial 20 = some state2132 :=
  stoppedRun_join (start:=2112) (m:=16) (n:=4)
    prefixTo2128 segment2128To2132

theorem segment2132To2136 :
    stoppedRun 2132 state2132 4 = some state2136 :=
  stoppedBatch%

theorem prefixTo2136 :
    stoppedRun 2112 initial 24 = some state2136 :=
  stoppedRun_join (start:=2112) (m:=20) (n:=4)
    prefixTo2132 segment2132To2136

theorem segment2136To2140 :
    stoppedRun 2136 state2136 4 = some state2140 :=
  stoppedBatch%

theorem prefixTo2140 :
    stoppedRun 2112 initial 28 = some state2140 :=
  stoppedRun_join (start:=2112) (m:=24) (n:=4)
    prefixTo2136 segment2136To2140

theorem segment2140To2144 :
    stoppedRun 2140 state2140 4 = some state2144 :=
  stoppedBatch%

theorem prefixTo2144 :
    stoppedRun 2112 initial 32 = some state2144 :=
  stoppedRun_join (start:=2112) (m:=28) (n:=4)
    prefixTo2140 segment2140To2144

theorem checked : stoppedRun 2112 initial 32 = some terminal :=
  prefixTo2144

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2112To2144
