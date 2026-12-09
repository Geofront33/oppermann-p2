import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1952To1984

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1952 : State := ⟨⟨(packedColumn% "boundary-1952.bin" 0), (packedColumn% "boundary-1952.bin" 1)⟩, ⟨(packedColumn% "boundary-1952.bin" 2), (packedColumn% "boundary-1952.bin" 3)⟩, (packedColumn% "boundary-1952.bin" 4)⟩
def state1956 : State := ⟨⟨(packedColumn% "boundary-1956.bin" 0), (packedColumn% "boundary-1956.bin" 1)⟩, ⟨(packedColumn% "boundary-1956.bin" 2), (packedColumn% "boundary-1956.bin" 3)⟩, (packedColumn% "boundary-1956.bin" 4)⟩
def state1960 : State := ⟨⟨(packedColumn% "boundary-1960.bin" 0), (packedColumn% "boundary-1960.bin" 1)⟩, ⟨(packedColumn% "boundary-1960.bin" 2), (packedColumn% "boundary-1960.bin" 3)⟩, (packedColumn% "boundary-1960.bin" 4)⟩
def state1964 : State := ⟨⟨(packedColumn% "boundary-1964.bin" 0), (packedColumn% "boundary-1964.bin" 1)⟩, ⟨(packedColumn% "boundary-1964.bin" 2), (packedColumn% "boundary-1964.bin" 3)⟩, (packedColumn% "boundary-1964.bin" 4)⟩
def state1968 : State := ⟨⟨(packedColumn% "boundary-1968.bin" 0), (packedColumn% "boundary-1968.bin" 1)⟩, ⟨(packedColumn% "boundary-1968.bin" 2), (packedColumn% "boundary-1968.bin" 3)⟩, (packedColumn% "boundary-1968.bin" 4)⟩
def state1972 : State := ⟨⟨(packedColumn% "boundary-1972.bin" 0), (packedColumn% "boundary-1972.bin" 1)⟩, ⟨(packedColumn% "boundary-1972.bin" 2), (packedColumn% "boundary-1972.bin" 3)⟩, (packedColumn% "boundary-1972.bin" 4)⟩
def state1976 : State := ⟨⟨(packedColumn% "boundary-1976.bin" 0), (packedColumn% "boundary-1976.bin" 1)⟩, ⟨(packedColumn% "boundary-1976.bin" 2), (packedColumn% "boundary-1976.bin" 3)⟩, (packedColumn% "boundary-1976.bin" 4)⟩
def state1980 : State := ⟨⟨(packedColumn% "boundary-1980.bin" 0), (packedColumn% "boundary-1980.bin" 1)⟩, ⟨(packedColumn% "boundary-1980.bin" 2), (packedColumn% "boundary-1980.bin" 3)⟩, (packedColumn% "boundary-1980.bin" 4)⟩
def state1984 : State := ⟨⟨(packedColumn% "boundary-1984.bin" 0), (packedColumn% "boundary-1984.bin" 1)⟩, ⟨(packedColumn% "boundary-1984.bin" 2), (packedColumn% "boundary-1984.bin" 3)⟩, (packedColumn% "boundary-1984.bin" 4)⟩
def initial : State := state1952
def terminal : State := state1984

theorem segment1952To1956 :
    stoppedRun 1952 state1952 4 = some state1956 :=
  stoppedBatch%

theorem prefixTo1956 :
    stoppedRun 1952 initial 4 = some state1956 :=
  segment1952To1956

theorem segment1956To1960 :
    stoppedRun 1956 state1956 4 = some state1960 :=
  stoppedBatch%

theorem prefixTo1960 :
    stoppedRun 1952 initial 8 = some state1960 :=
  stoppedRun_join (start:=1952) (m:=4) (n:=4)
    prefixTo1956 segment1956To1960

theorem segment1960To1964 :
    stoppedRun 1960 state1960 4 = some state1964 :=
  stoppedBatch%

theorem prefixTo1964 :
    stoppedRun 1952 initial 12 = some state1964 :=
  stoppedRun_join (start:=1952) (m:=8) (n:=4)
    prefixTo1960 segment1960To1964

theorem segment1964To1968 :
    stoppedRun 1964 state1964 4 = some state1968 :=
  stoppedBatch%

theorem prefixTo1968 :
    stoppedRun 1952 initial 16 = some state1968 :=
  stoppedRun_join (start:=1952) (m:=12) (n:=4)
    prefixTo1964 segment1964To1968

theorem segment1968To1972 :
    stoppedRun 1968 state1968 4 = some state1972 :=
  stoppedBatch%

theorem prefixTo1972 :
    stoppedRun 1952 initial 20 = some state1972 :=
  stoppedRun_join (start:=1952) (m:=16) (n:=4)
    prefixTo1968 segment1968To1972

theorem segment1972To1976 :
    stoppedRun 1972 state1972 4 = some state1976 :=
  stoppedBatch%

theorem prefixTo1976 :
    stoppedRun 1952 initial 24 = some state1976 :=
  stoppedRun_join (start:=1952) (m:=20) (n:=4)
    prefixTo1972 segment1972To1976

theorem segment1976To1980 :
    stoppedRun 1976 state1976 4 = some state1980 :=
  stoppedBatch%

theorem prefixTo1980 :
    stoppedRun 1952 initial 28 = some state1980 :=
  stoppedRun_join (start:=1952) (m:=24) (n:=4)
    prefixTo1976 segment1976To1980

theorem segment1980To1984 :
    stoppedRun 1980 state1980 4 = some state1984 :=
  stoppedBatch%

theorem prefixTo1984 :
    stoppedRun 1952 initial 32 = some state1984 :=
  stoppedRun_join (start:=1952) (m:=28) (n:=4)
    prefixTo1980 segment1980To1984

theorem checked : stoppedRun 1952 initial 32 = some terminal :=
  prefixTo1984

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1952To1984
