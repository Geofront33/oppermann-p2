import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1504To1536

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1504 : State := ⟨⟨(packedColumn% "boundary-1504.bin" 0), (packedColumn% "boundary-1504.bin" 1)⟩, ⟨(packedColumn% "boundary-1504.bin" 2), (packedColumn% "boundary-1504.bin" 3)⟩, (packedColumn% "boundary-1504.bin" 4)⟩
def state1508 : State := ⟨⟨(packedColumn% "boundary-1508.bin" 0), (packedColumn% "boundary-1508.bin" 1)⟩, ⟨(packedColumn% "boundary-1508.bin" 2), (packedColumn% "boundary-1508.bin" 3)⟩, (packedColumn% "boundary-1508.bin" 4)⟩
def state1512 : State := ⟨⟨(packedColumn% "boundary-1512.bin" 0), (packedColumn% "boundary-1512.bin" 1)⟩, ⟨(packedColumn% "boundary-1512.bin" 2), (packedColumn% "boundary-1512.bin" 3)⟩, (packedColumn% "boundary-1512.bin" 4)⟩
def state1516 : State := ⟨⟨(packedColumn% "boundary-1516.bin" 0), (packedColumn% "boundary-1516.bin" 1)⟩, ⟨(packedColumn% "boundary-1516.bin" 2), (packedColumn% "boundary-1516.bin" 3)⟩, (packedColumn% "boundary-1516.bin" 4)⟩
def state1520 : State := ⟨⟨(packedColumn% "boundary-1520.bin" 0), (packedColumn% "boundary-1520.bin" 1)⟩, ⟨(packedColumn% "boundary-1520.bin" 2), (packedColumn% "boundary-1520.bin" 3)⟩, (packedColumn% "boundary-1520.bin" 4)⟩
def state1524 : State := ⟨⟨(packedColumn% "boundary-1524.bin" 0), (packedColumn% "boundary-1524.bin" 1)⟩, ⟨(packedColumn% "boundary-1524.bin" 2), (packedColumn% "boundary-1524.bin" 3)⟩, (packedColumn% "boundary-1524.bin" 4)⟩
def state1528 : State := ⟨⟨(packedColumn% "boundary-1528.bin" 0), (packedColumn% "boundary-1528.bin" 1)⟩, ⟨(packedColumn% "boundary-1528.bin" 2), (packedColumn% "boundary-1528.bin" 3)⟩, (packedColumn% "boundary-1528.bin" 4)⟩
def state1532 : State := ⟨⟨(packedColumn% "boundary-1532.bin" 0), (packedColumn% "boundary-1532.bin" 1)⟩, ⟨(packedColumn% "boundary-1532.bin" 2), (packedColumn% "boundary-1532.bin" 3)⟩, (packedColumn% "boundary-1532.bin" 4)⟩
def state1536 : State := ⟨⟨(packedColumn% "boundary-1536.bin" 0), (packedColumn% "boundary-1536.bin" 1)⟩, ⟨(packedColumn% "boundary-1536.bin" 2), (packedColumn% "boundary-1536.bin" 3)⟩, (packedColumn% "boundary-1536.bin" 4)⟩
def initial : State := state1504
def terminal : State := state1536

theorem segment1504To1508 :
    stoppedRun 1504 state1504 4 = some state1508 :=
  stoppedBatch%

theorem prefixTo1508 :
    stoppedRun 1504 initial 4 = some state1508 :=
  segment1504To1508

theorem segment1508To1512 :
    stoppedRun 1508 state1508 4 = some state1512 :=
  stoppedBatch%

theorem prefixTo1512 :
    stoppedRun 1504 initial 8 = some state1512 :=
  stoppedRun_join (start:=1504) (m:=4) (n:=4)
    prefixTo1508 segment1508To1512

theorem segment1512To1516 :
    stoppedRun 1512 state1512 4 = some state1516 :=
  stoppedBatch%

theorem prefixTo1516 :
    stoppedRun 1504 initial 12 = some state1516 :=
  stoppedRun_join (start:=1504) (m:=8) (n:=4)
    prefixTo1512 segment1512To1516

theorem segment1516To1520 :
    stoppedRun 1516 state1516 4 = some state1520 :=
  stoppedBatch%

theorem prefixTo1520 :
    stoppedRun 1504 initial 16 = some state1520 :=
  stoppedRun_join (start:=1504) (m:=12) (n:=4)
    prefixTo1516 segment1516To1520

theorem segment1520To1524 :
    stoppedRun 1520 state1520 4 = some state1524 :=
  stoppedBatch%

theorem prefixTo1524 :
    stoppedRun 1504 initial 20 = some state1524 :=
  stoppedRun_join (start:=1504) (m:=16) (n:=4)
    prefixTo1520 segment1520To1524

theorem segment1524To1528 :
    stoppedRun 1524 state1524 4 = some state1528 :=
  stoppedBatch%

theorem prefixTo1528 :
    stoppedRun 1504 initial 24 = some state1528 :=
  stoppedRun_join (start:=1504) (m:=20) (n:=4)
    prefixTo1524 segment1524To1528

theorem segment1528To1532 :
    stoppedRun 1528 state1528 4 = some state1532 :=
  stoppedBatch%

theorem prefixTo1532 :
    stoppedRun 1504 initial 28 = some state1532 :=
  stoppedRun_join (start:=1504) (m:=24) (n:=4)
    prefixTo1528 segment1528To1532

theorem segment1532To1536 :
    stoppedRun 1532 state1532 4 = some state1536 :=
  stoppedBatch%

theorem prefixTo1536 :
    stoppedRun 1504 initial 32 = some state1536 :=
  stoppedRun_join (start:=1504) (m:=28) (n:=4)
    prefixTo1532 segment1532To1536

theorem checked : stoppedRun 1504 initial 32 = some terminal :=
  prefixTo1536

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1504To1536
