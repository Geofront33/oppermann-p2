import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2016To2048

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2016 : State := ⟨⟨(packedColumn% "boundary-2016.bin" 0), (packedColumn% "boundary-2016.bin" 1)⟩, ⟨(packedColumn% "boundary-2016.bin" 2), (packedColumn% "boundary-2016.bin" 3)⟩, (packedColumn% "boundary-2016.bin" 4)⟩
def state2020 : State := ⟨⟨(packedColumn% "boundary-2020.bin" 0), (packedColumn% "boundary-2020.bin" 1)⟩, ⟨(packedColumn% "boundary-2020.bin" 2), (packedColumn% "boundary-2020.bin" 3)⟩, (packedColumn% "boundary-2020.bin" 4)⟩
def state2024 : State := ⟨⟨(packedColumn% "boundary-2024.bin" 0), (packedColumn% "boundary-2024.bin" 1)⟩, ⟨(packedColumn% "boundary-2024.bin" 2), (packedColumn% "boundary-2024.bin" 3)⟩, (packedColumn% "boundary-2024.bin" 4)⟩
def state2028 : State := ⟨⟨(packedColumn% "boundary-2028.bin" 0), (packedColumn% "boundary-2028.bin" 1)⟩, ⟨(packedColumn% "boundary-2028.bin" 2), (packedColumn% "boundary-2028.bin" 3)⟩, (packedColumn% "boundary-2028.bin" 4)⟩
def state2032 : State := ⟨⟨(packedColumn% "boundary-2032.bin" 0), (packedColumn% "boundary-2032.bin" 1)⟩, ⟨(packedColumn% "boundary-2032.bin" 2), (packedColumn% "boundary-2032.bin" 3)⟩, (packedColumn% "boundary-2032.bin" 4)⟩
def state2036 : State := ⟨⟨(packedColumn% "boundary-2036.bin" 0), (packedColumn% "boundary-2036.bin" 1)⟩, ⟨(packedColumn% "boundary-2036.bin" 2), (packedColumn% "boundary-2036.bin" 3)⟩, (packedColumn% "boundary-2036.bin" 4)⟩
def state2040 : State := ⟨⟨(packedColumn% "boundary-2040.bin" 0), (packedColumn% "boundary-2040.bin" 1)⟩, ⟨(packedColumn% "boundary-2040.bin" 2), (packedColumn% "boundary-2040.bin" 3)⟩, (packedColumn% "boundary-2040.bin" 4)⟩
def state2044 : State := ⟨⟨(packedColumn% "boundary-2044.bin" 0), (packedColumn% "boundary-2044.bin" 1)⟩, ⟨(packedColumn% "boundary-2044.bin" 2), (packedColumn% "boundary-2044.bin" 3)⟩, (packedColumn% "boundary-2044.bin" 4)⟩
def state2048 : State := ⟨⟨(packedColumn% "boundary-2048.bin" 0), (packedColumn% "boundary-2048.bin" 1)⟩, ⟨(packedColumn% "boundary-2048.bin" 2), (packedColumn% "boundary-2048.bin" 3)⟩, (packedColumn% "boundary-2048.bin" 4)⟩
def initial : State := state2016
def terminal : State := state2048

theorem segment2016To2020 :
    stoppedRun 2016 state2016 4 = some state2020 :=
  stoppedBatch%

theorem prefixTo2020 :
    stoppedRun 2016 initial 4 = some state2020 :=
  segment2016To2020

theorem segment2020To2024 :
    stoppedRun 2020 state2020 4 = some state2024 :=
  stoppedBatch%

theorem prefixTo2024 :
    stoppedRun 2016 initial 8 = some state2024 :=
  stoppedRun_join (start:=2016) (m:=4) (n:=4)
    prefixTo2020 segment2020To2024

theorem segment2024To2028 :
    stoppedRun 2024 state2024 4 = some state2028 :=
  stoppedBatch%

theorem prefixTo2028 :
    stoppedRun 2016 initial 12 = some state2028 :=
  stoppedRun_join (start:=2016) (m:=8) (n:=4)
    prefixTo2024 segment2024To2028

theorem segment2028To2032 :
    stoppedRun 2028 state2028 4 = some state2032 :=
  stoppedBatch%

theorem prefixTo2032 :
    stoppedRun 2016 initial 16 = some state2032 :=
  stoppedRun_join (start:=2016) (m:=12) (n:=4)
    prefixTo2028 segment2028To2032

theorem segment2032To2036 :
    stoppedRun 2032 state2032 4 = some state2036 :=
  stoppedBatch%

theorem prefixTo2036 :
    stoppedRun 2016 initial 20 = some state2036 :=
  stoppedRun_join (start:=2016) (m:=16) (n:=4)
    prefixTo2032 segment2032To2036

theorem segment2036To2040 :
    stoppedRun 2036 state2036 4 = some state2040 :=
  stoppedBatch%

theorem prefixTo2040 :
    stoppedRun 2016 initial 24 = some state2040 :=
  stoppedRun_join (start:=2016) (m:=20) (n:=4)
    prefixTo2036 segment2036To2040

theorem segment2040To2044 :
    stoppedRun 2040 state2040 4 = some state2044 :=
  stoppedBatch%

theorem prefixTo2044 :
    stoppedRun 2016 initial 28 = some state2044 :=
  stoppedRun_join (start:=2016) (m:=24) (n:=4)
    prefixTo2040 segment2040To2044

theorem segment2044To2048 :
    stoppedRun 2044 state2044 4 = some state2048 :=
  stoppedBatch%

theorem prefixTo2048 :
    stoppedRun 2016 initial 32 = some state2048 :=
  stoppedRun_join (start:=2016) (m:=28) (n:=4)
    prefixTo2044 segment2044To2048

theorem checked : stoppedRun 2016 initial 32 = some terminal :=
  prefixTo2048

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2016To2048
