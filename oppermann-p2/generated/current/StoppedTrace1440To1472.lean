import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1440To1472

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1440 : State := ⟨⟨(packedColumn% "boundary-1440.bin" 0), (packedColumn% "boundary-1440.bin" 1)⟩, ⟨(packedColumn% "boundary-1440.bin" 2), (packedColumn% "boundary-1440.bin" 3)⟩, (packedColumn% "boundary-1440.bin" 4)⟩
def state1444 : State := ⟨⟨(packedColumn% "boundary-1444.bin" 0), (packedColumn% "boundary-1444.bin" 1)⟩, ⟨(packedColumn% "boundary-1444.bin" 2), (packedColumn% "boundary-1444.bin" 3)⟩, (packedColumn% "boundary-1444.bin" 4)⟩
def state1448 : State := ⟨⟨(packedColumn% "boundary-1448.bin" 0), (packedColumn% "boundary-1448.bin" 1)⟩, ⟨(packedColumn% "boundary-1448.bin" 2), (packedColumn% "boundary-1448.bin" 3)⟩, (packedColumn% "boundary-1448.bin" 4)⟩
def state1452 : State := ⟨⟨(packedColumn% "boundary-1452.bin" 0), (packedColumn% "boundary-1452.bin" 1)⟩, ⟨(packedColumn% "boundary-1452.bin" 2), (packedColumn% "boundary-1452.bin" 3)⟩, (packedColumn% "boundary-1452.bin" 4)⟩
def state1456 : State := ⟨⟨(packedColumn% "boundary-1456.bin" 0), (packedColumn% "boundary-1456.bin" 1)⟩, ⟨(packedColumn% "boundary-1456.bin" 2), (packedColumn% "boundary-1456.bin" 3)⟩, (packedColumn% "boundary-1456.bin" 4)⟩
def state1460 : State := ⟨⟨(packedColumn% "boundary-1460.bin" 0), (packedColumn% "boundary-1460.bin" 1)⟩, ⟨(packedColumn% "boundary-1460.bin" 2), (packedColumn% "boundary-1460.bin" 3)⟩, (packedColumn% "boundary-1460.bin" 4)⟩
def state1464 : State := ⟨⟨(packedColumn% "boundary-1464.bin" 0), (packedColumn% "boundary-1464.bin" 1)⟩, ⟨(packedColumn% "boundary-1464.bin" 2), (packedColumn% "boundary-1464.bin" 3)⟩, (packedColumn% "boundary-1464.bin" 4)⟩
def state1468 : State := ⟨⟨(packedColumn% "boundary-1468.bin" 0), (packedColumn% "boundary-1468.bin" 1)⟩, ⟨(packedColumn% "boundary-1468.bin" 2), (packedColumn% "boundary-1468.bin" 3)⟩, (packedColumn% "boundary-1468.bin" 4)⟩
def state1472 : State := ⟨⟨(packedColumn% "boundary-1472.bin" 0), (packedColumn% "boundary-1472.bin" 1)⟩, ⟨(packedColumn% "boundary-1472.bin" 2), (packedColumn% "boundary-1472.bin" 3)⟩, (packedColumn% "boundary-1472.bin" 4)⟩
def initial : State := state1440
def terminal : State := state1472

theorem segment1440To1444 :
    stoppedRun 1440 state1440 4 = some state1444 :=
  stoppedBatch%

theorem prefixTo1444 :
    stoppedRun 1440 initial 4 = some state1444 :=
  segment1440To1444

theorem segment1444To1448 :
    stoppedRun 1444 state1444 4 = some state1448 :=
  stoppedBatch%

theorem prefixTo1448 :
    stoppedRun 1440 initial 8 = some state1448 :=
  stoppedRun_join (start:=1440) (m:=4) (n:=4)
    prefixTo1444 segment1444To1448

theorem segment1448To1452 :
    stoppedRun 1448 state1448 4 = some state1452 :=
  stoppedBatch%

theorem prefixTo1452 :
    stoppedRun 1440 initial 12 = some state1452 :=
  stoppedRun_join (start:=1440) (m:=8) (n:=4)
    prefixTo1448 segment1448To1452

theorem segment1452To1456 :
    stoppedRun 1452 state1452 4 = some state1456 :=
  stoppedBatch%

theorem prefixTo1456 :
    stoppedRun 1440 initial 16 = some state1456 :=
  stoppedRun_join (start:=1440) (m:=12) (n:=4)
    prefixTo1452 segment1452To1456

theorem segment1456To1460 :
    stoppedRun 1456 state1456 4 = some state1460 :=
  stoppedBatch%

theorem prefixTo1460 :
    stoppedRun 1440 initial 20 = some state1460 :=
  stoppedRun_join (start:=1440) (m:=16) (n:=4)
    prefixTo1456 segment1456To1460

theorem segment1460To1464 :
    stoppedRun 1460 state1460 4 = some state1464 :=
  stoppedBatch%

theorem prefixTo1464 :
    stoppedRun 1440 initial 24 = some state1464 :=
  stoppedRun_join (start:=1440) (m:=20) (n:=4)
    prefixTo1460 segment1460To1464

theorem segment1464To1468 :
    stoppedRun 1464 state1464 4 = some state1468 :=
  stoppedBatch%

theorem prefixTo1468 :
    stoppedRun 1440 initial 28 = some state1468 :=
  stoppedRun_join (start:=1440) (m:=24) (n:=4)
    prefixTo1464 segment1464To1468

theorem segment1468To1472 :
    stoppedRun 1468 state1468 4 = some state1472 :=
  stoppedBatch%

theorem prefixTo1472 :
    stoppedRun 1440 initial 32 = some state1472 :=
  stoppedRun_join (start:=1440) (m:=28) (n:=4)
    prefixTo1468 segment1468To1472

theorem checked : stoppedRun 1440 initial 32 = some terminal :=
  prefixTo1472

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1440To1472
