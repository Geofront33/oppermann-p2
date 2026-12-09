import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2176To2208

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2176 : State := ⟨⟨(packedColumn% "boundary-2176.bin" 0), (packedColumn% "boundary-2176.bin" 1)⟩, ⟨(packedColumn% "boundary-2176.bin" 2), (packedColumn% "boundary-2176.bin" 3)⟩, (packedColumn% "boundary-2176.bin" 4)⟩
def state2180 : State := ⟨⟨(packedColumn% "boundary-2180.bin" 0), (packedColumn% "boundary-2180.bin" 1)⟩, ⟨(packedColumn% "boundary-2180.bin" 2), (packedColumn% "boundary-2180.bin" 3)⟩, (packedColumn% "boundary-2180.bin" 4)⟩
def state2184 : State := ⟨⟨(packedColumn% "boundary-2184.bin" 0), (packedColumn% "boundary-2184.bin" 1)⟩, ⟨(packedColumn% "boundary-2184.bin" 2), (packedColumn% "boundary-2184.bin" 3)⟩, (packedColumn% "boundary-2184.bin" 4)⟩
def state2188 : State := ⟨⟨(packedColumn% "boundary-2188.bin" 0), (packedColumn% "boundary-2188.bin" 1)⟩, ⟨(packedColumn% "boundary-2188.bin" 2), (packedColumn% "boundary-2188.bin" 3)⟩, (packedColumn% "boundary-2188.bin" 4)⟩
def state2192 : State := ⟨⟨(packedColumn% "boundary-2192.bin" 0), (packedColumn% "boundary-2192.bin" 1)⟩, ⟨(packedColumn% "boundary-2192.bin" 2), (packedColumn% "boundary-2192.bin" 3)⟩, (packedColumn% "boundary-2192.bin" 4)⟩
def state2196 : State := ⟨⟨(packedColumn% "boundary-2196.bin" 0), (packedColumn% "boundary-2196.bin" 1)⟩, ⟨(packedColumn% "boundary-2196.bin" 2), (packedColumn% "boundary-2196.bin" 3)⟩, (packedColumn% "boundary-2196.bin" 4)⟩
def state2200 : State := ⟨⟨(packedColumn% "boundary-2200.bin" 0), (packedColumn% "boundary-2200.bin" 1)⟩, ⟨(packedColumn% "boundary-2200.bin" 2), (packedColumn% "boundary-2200.bin" 3)⟩, (packedColumn% "boundary-2200.bin" 4)⟩
def state2204 : State := ⟨⟨(packedColumn% "boundary-2204.bin" 0), (packedColumn% "boundary-2204.bin" 1)⟩, ⟨(packedColumn% "boundary-2204.bin" 2), (packedColumn% "boundary-2204.bin" 3)⟩, (packedColumn% "boundary-2204.bin" 4)⟩
def state2208 : State := ⟨⟨(packedColumn% "boundary-2208.bin" 0), (packedColumn% "boundary-2208.bin" 1)⟩, ⟨(packedColumn% "boundary-2208.bin" 2), (packedColumn% "boundary-2208.bin" 3)⟩, (packedColumn% "boundary-2208.bin" 4)⟩
def initial : State := state2176
def terminal : State := state2208

theorem segment2176To2180 :
    stoppedRun 2176 state2176 4 = some state2180 :=
  stoppedBatch%

theorem prefixTo2180 :
    stoppedRun 2176 initial 4 = some state2180 :=
  segment2176To2180

theorem segment2180To2184 :
    stoppedRun 2180 state2180 4 = some state2184 :=
  stoppedBatch%

theorem prefixTo2184 :
    stoppedRun 2176 initial 8 = some state2184 :=
  stoppedRun_join (start:=2176) (m:=4) (n:=4)
    prefixTo2180 segment2180To2184

theorem segment2184To2188 :
    stoppedRun 2184 state2184 4 = some state2188 :=
  stoppedBatch%

theorem prefixTo2188 :
    stoppedRun 2176 initial 12 = some state2188 :=
  stoppedRun_join (start:=2176) (m:=8) (n:=4)
    prefixTo2184 segment2184To2188

theorem segment2188To2192 :
    stoppedRun 2188 state2188 4 = some state2192 :=
  stoppedBatch%

theorem prefixTo2192 :
    stoppedRun 2176 initial 16 = some state2192 :=
  stoppedRun_join (start:=2176) (m:=12) (n:=4)
    prefixTo2188 segment2188To2192

theorem segment2192To2196 :
    stoppedRun 2192 state2192 4 = some state2196 :=
  stoppedBatch%

theorem prefixTo2196 :
    stoppedRun 2176 initial 20 = some state2196 :=
  stoppedRun_join (start:=2176) (m:=16) (n:=4)
    prefixTo2192 segment2192To2196

theorem segment2196To2200 :
    stoppedRun 2196 state2196 4 = some state2200 :=
  stoppedBatch%

theorem prefixTo2200 :
    stoppedRun 2176 initial 24 = some state2200 :=
  stoppedRun_join (start:=2176) (m:=20) (n:=4)
    prefixTo2196 segment2196To2200

theorem segment2200To2204 :
    stoppedRun 2200 state2200 4 = some state2204 :=
  stoppedBatch%

theorem prefixTo2204 :
    stoppedRun 2176 initial 28 = some state2204 :=
  stoppedRun_join (start:=2176) (m:=24) (n:=4)
    prefixTo2200 segment2200To2204

theorem segment2204To2208 :
    stoppedRun 2204 state2204 4 = some state2208 :=
  stoppedBatch%

theorem prefixTo2208 :
    stoppedRun 2176 initial 32 = some state2208 :=
  stoppedRun_join (start:=2176) (m:=28) (n:=4)
    prefixTo2204 segment2204To2208

theorem checked : stoppedRun 2176 initial 32 = some terminal :=
  prefixTo2208

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2176To2208
