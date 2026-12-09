import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2080To2112

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2080 : State := ⟨⟨(packedColumn% "boundary-2080.bin" 0), (packedColumn% "boundary-2080.bin" 1)⟩, ⟨(packedColumn% "boundary-2080.bin" 2), (packedColumn% "boundary-2080.bin" 3)⟩, (packedColumn% "boundary-2080.bin" 4)⟩
def state2084 : State := ⟨⟨(packedColumn% "boundary-2084.bin" 0), (packedColumn% "boundary-2084.bin" 1)⟩, ⟨(packedColumn% "boundary-2084.bin" 2), (packedColumn% "boundary-2084.bin" 3)⟩, (packedColumn% "boundary-2084.bin" 4)⟩
def state2088 : State := ⟨⟨(packedColumn% "boundary-2088.bin" 0), (packedColumn% "boundary-2088.bin" 1)⟩, ⟨(packedColumn% "boundary-2088.bin" 2), (packedColumn% "boundary-2088.bin" 3)⟩, (packedColumn% "boundary-2088.bin" 4)⟩
def state2092 : State := ⟨⟨(packedColumn% "boundary-2092.bin" 0), (packedColumn% "boundary-2092.bin" 1)⟩, ⟨(packedColumn% "boundary-2092.bin" 2), (packedColumn% "boundary-2092.bin" 3)⟩, (packedColumn% "boundary-2092.bin" 4)⟩
def state2096 : State := ⟨⟨(packedColumn% "boundary-2096.bin" 0), (packedColumn% "boundary-2096.bin" 1)⟩, ⟨(packedColumn% "boundary-2096.bin" 2), (packedColumn% "boundary-2096.bin" 3)⟩, (packedColumn% "boundary-2096.bin" 4)⟩
def state2100 : State := ⟨⟨(packedColumn% "boundary-2100.bin" 0), (packedColumn% "boundary-2100.bin" 1)⟩, ⟨(packedColumn% "boundary-2100.bin" 2), (packedColumn% "boundary-2100.bin" 3)⟩, (packedColumn% "boundary-2100.bin" 4)⟩
def state2104 : State := ⟨⟨(packedColumn% "boundary-2104.bin" 0), (packedColumn% "boundary-2104.bin" 1)⟩, ⟨(packedColumn% "boundary-2104.bin" 2), (packedColumn% "boundary-2104.bin" 3)⟩, (packedColumn% "boundary-2104.bin" 4)⟩
def state2108 : State := ⟨⟨(packedColumn% "boundary-2108.bin" 0), (packedColumn% "boundary-2108.bin" 1)⟩, ⟨(packedColumn% "boundary-2108.bin" 2), (packedColumn% "boundary-2108.bin" 3)⟩, (packedColumn% "boundary-2108.bin" 4)⟩
def state2112 : State := ⟨⟨(packedColumn% "boundary-2112.bin" 0), (packedColumn% "boundary-2112.bin" 1)⟩, ⟨(packedColumn% "boundary-2112.bin" 2), (packedColumn% "boundary-2112.bin" 3)⟩, (packedColumn% "boundary-2112.bin" 4)⟩
def initial : State := state2080
def terminal : State := state2112

theorem segment2080To2084 :
    stoppedRun 2080 state2080 4 = some state2084 :=
  stoppedBatch%

theorem prefixTo2084 :
    stoppedRun 2080 initial 4 = some state2084 :=
  segment2080To2084

theorem segment2084To2088 :
    stoppedRun 2084 state2084 4 = some state2088 :=
  stoppedBatch%

theorem prefixTo2088 :
    stoppedRun 2080 initial 8 = some state2088 :=
  stoppedRun_join (start:=2080) (m:=4) (n:=4)
    prefixTo2084 segment2084To2088

theorem segment2088To2092 :
    stoppedRun 2088 state2088 4 = some state2092 :=
  stoppedBatch%

theorem prefixTo2092 :
    stoppedRun 2080 initial 12 = some state2092 :=
  stoppedRun_join (start:=2080) (m:=8) (n:=4)
    prefixTo2088 segment2088To2092

theorem segment2092To2096 :
    stoppedRun 2092 state2092 4 = some state2096 :=
  stoppedBatch%

theorem prefixTo2096 :
    stoppedRun 2080 initial 16 = some state2096 :=
  stoppedRun_join (start:=2080) (m:=12) (n:=4)
    prefixTo2092 segment2092To2096

theorem segment2096To2100 :
    stoppedRun 2096 state2096 4 = some state2100 :=
  stoppedBatch%

theorem prefixTo2100 :
    stoppedRun 2080 initial 20 = some state2100 :=
  stoppedRun_join (start:=2080) (m:=16) (n:=4)
    prefixTo2096 segment2096To2100

theorem segment2100To2104 :
    stoppedRun 2100 state2100 4 = some state2104 :=
  stoppedBatch%

theorem prefixTo2104 :
    stoppedRun 2080 initial 24 = some state2104 :=
  stoppedRun_join (start:=2080) (m:=20) (n:=4)
    prefixTo2100 segment2100To2104

theorem segment2104To2108 :
    stoppedRun 2104 state2104 4 = some state2108 :=
  stoppedBatch%

theorem prefixTo2108 :
    stoppedRun 2080 initial 28 = some state2108 :=
  stoppedRun_join (start:=2080) (m:=24) (n:=4)
    prefixTo2104 segment2104To2108

theorem segment2108To2112 :
    stoppedRun 2108 state2108 4 = some state2112 :=
  stoppedBatch%

theorem prefixTo2112 :
    stoppedRun 2080 initial 32 = some state2112 :=
  stoppedRun_join (start:=2080) (m:=28) (n:=4)
    prefixTo2108 segment2108To2112

theorem checked : stoppedRun 2080 initial 32 = some terminal :=
  prefixTo2112

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2080To2112
