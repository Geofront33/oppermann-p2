import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2048To2080

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2048 : State := ⟨⟨(packedColumn% "boundary-2048.bin" 0), (packedColumn% "boundary-2048.bin" 1)⟩, ⟨(packedColumn% "boundary-2048.bin" 2), (packedColumn% "boundary-2048.bin" 3)⟩, (packedColumn% "boundary-2048.bin" 4)⟩
def state2052 : State := ⟨⟨(packedColumn% "boundary-2052.bin" 0), (packedColumn% "boundary-2052.bin" 1)⟩, ⟨(packedColumn% "boundary-2052.bin" 2), (packedColumn% "boundary-2052.bin" 3)⟩, (packedColumn% "boundary-2052.bin" 4)⟩
def state2056 : State := ⟨⟨(packedColumn% "boundary-2056.bin" 0), (packedColumn% "boundary-2056.bin" 1)⟩, ⟨(packedColumn% "boundary-2056.bin" 2), (packedColumn% "boundary-2056.bin" 3)⟩, (packedColumn% "boundary-2056.bin" 4)⟩
def state2060 : State := ⟨⟨(packedColumn% "boundary-2060.bin" 0), (packedColumn% "boundary-2060.bin" 1)⟩, ⟨(packedColumn% "boundary-2060.bin" 2), (packedColumn% "boundary-2060.bin" 3)⟩, (packedColumn% "boundary-2060.bin" 4)⟩
def state2064 : State := ⟨⟨(packedColumn% "boundary-2064.bin" 0), (packedColumn% "boundary-2064.bin" 1)⟩, ⟨(packedColumn% "boundary-2064.bin" 2), (packedColumn% "boundary-2064.bin" 3)⟩, (packedColumn% "boundary-2064.bin" 4)⟩
def state2068 : State := ⟨⟨(packedColumn% "boundary-2068.bin" 0), (packedColumn% "boundary-2068.bin" 1)⟩, ⟨(packedColumn% "boundary-2068.bin" 2), (packedColumn% "boundary-2068.bin" 3)⟩, (packedColumn% "boundary-2068.bin" 4)⟩
def state2072 : State := ⟨⟨(packedColumn% "boundary-2072.bin" 0), (packedColumn% "boundary-2072.bin" 1)⟩, ⟨(packedColumn% "boundary-2072.bin" 2), (packedColumn% "boundary-2072.bin" 3)⟩, (packedColumn% "boundary-2072.bin" 4)⟩
def state2076 : State := ⟨⟨(packedColumn% "boundary-2076.bin" 0), (packedColumn% "boundary-2076.bin" 1)⟩, ⟨(packedColumn% "boundary-2076.bin" 2), (packedColumn% "boundary-2076.bin" 3)⟩, (packedColumn% "boundary-2076.bin" 4)⟩
def state2080 : State := ⟨⟨(packedColumn% "boundary-2080.bin" 0), (packedColumn% "boundary-2080.bin" 1)⟩, ⟨(packedColumn% "boundary-2080.bin" 2), (packedColumn% "boundary-2080.bin" 3)⟩, (packedColumn% "boundary-2080.bin" 4)⟩
def initial : State := state2048
def terminal : State := state2080

theorem segment2048To2052 :
    stoppedRun 2048 state2048 4 = some state2052 :=
  stoppedBatch%

theorem prefixTo2052 :
    stoppedRun 2048 initial 4 = some state2052 :=
  segment2048To2052

theorem segment2052To2056 :
    stoppedRun 2052 state2052 4 = some state2056 :=
  stoppedBatch%

theorem prefixTo2056 :
    stoppedRun 2048 initial 8 = some state2056 :=
  stoppedRun_join (start:=2048) (m:=4) (n:=4)
    prefixTo2052 segment2052To2056

theorem segment2056To2060 :
    stoppedRun 2056 state2056 4 = some state2060 :=
  stoppedBatch%

theorem prefixTo2060 :
    stoppedRun 2048 initial 12 = some state2060 :=
  stoppedRun_join (start:=2048) (m:=8) (n:=4)
    prefixTo2056 segment2056To2060

theorem segment2060To2064 :
    stoppedRun 2060 state2060 4 = some state2064 :=
  stoppedBatch%

theorem prefixTo2064 :
    stoppedRun 2048 initial 16 = some state2064 :=
  stoppedRun_join (start:=2048) (m:=12) (n:=4)
    prefixTo2060 segment2060To2064

theorem segment2064To2068 :
    stoppedRun 2064 state2064 4 = some state2068 :=
  stoppedBatch%

theorem prefixTo2068 :
    stoppedRun 2048 initial 20 = some state2068 :=
  stoppedRun_join (start:=2048) (m:=16) (n:=4)
    prefixTo2064 segment2064To2068

theorem segment2068To2072 :
    stoppedRun 2068 state2068 4 = some state2072 :=
  stoppedBatch%

theorem prefixTo2072 :
    stoppedRun 2048 initial 24 = some state2072 :=
  stoppedRun_join (start:=2048) (m:=20) (n:=4)
    prefixTo2068 segment2068To2072

theorem segment2072To2076 :
    stoppedRun 2072 state2072 4 = some state2076 :=
  stoppedBatch%

theorem prefixTo2076 :
    stoppedRun 2048 initial 28 = some state2076 :=
  stoppedRun_join (start:=2048) (m:=24) (n:=4)
    prefixTo2072 segment2072To2076

theorem segment2076To2080 :
    stoppedRun 2076 state2076 4 = some state2080 :=
  stoppedBatch%

theorem prefixTo2080 :
    stoppedRun 2048 initial 32 = some state2080 :=
  stoppedRun_join (start:=2048) (m:=28) (n:=4)
    prefixTo2076 segment2076To2080

theorem checked : stoppedRun 2048 initial 32 = some terminal :=
  prefixTo2080

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2048To2080
