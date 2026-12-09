import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1376To1408

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1376 : State := ⟨⟨(packedColumn% "boundary-1376.bin" 0), (packedColumn% "boundary-1376.bin" 1)⟩, ⟨(packedColumn% "boundary-1376.bin" 2), (packedColumn% "boundary-1376.bin" 3)⟩, (packedColumn% "boundary-1376.bin" 4)⟩
def state1380 : State := ⟨⟨(packedColumn% "boundary-1380.bin" 0), (packedColumn% "boundary-1380.bin" 1)⟩, ⟨(packedColumn% "boundary-1380.bin" 2), (packedColumn% "boundary-1380.bin" 3)⟩, (packedColumn% "boundary-1380.bin" 4)⟩
def state1384 : State := ⟨⟨(packedColumn% "boundary-1384.bin" 0), (packedColumn% "boundary-1384.bin" 1)⟩, ⟨(packedColumn% "boundary-1384.bin" 2), (packedColumn% "boundary-1384.bin" 3)⟩, (packedColumn% "boundary-1384.bin" 4)⟩
def state1388 : State := ⟨⟨(packedColumn% "boundary-1388.bin" 0), (packedColumn% "boundary-1388.bin" 1)⟩, ⟨(packedColumn% "boundary-1388.bin" 2), (packedColumn% "boundary-1388.bin" 3)⟩, (packedColumn% "boundary-1388.bin" 4)⟩
def state1392 : State := ⟨⟨(packedColumn% "boundary-1392.bin" 0), (packedColumn% "boundary-1392.bin" 1)⟩, ⟨(packedColumn% "boundary-1392.bin" 2), (packedColumn% "boundary-1392.bin" 3)⟩, (packedColumn% "boundary-1392.bin" 4)⟩
def state1396 : State := ⟨⟨(packedColumn% "boundary-1396.bin" 0), (packedColumn% "boundary-1396.bin" 1)⟩, ⟨(packedColumn% "boundary-1396.bin" 2), (packedColumn% "boundary-1396.bin" 3)⟩, (packedColumn% "boundary-1396.bin" 4)⟩
def state1400 : State := ⟨⟨(packedColumn% "boundary-1400.bin" 0), (packedColumn% "boundary-1400.bin" 1)⟩, ⟨(packedColumn% "boundary-1400.bin" 2), (packedColumn% "boundary-1400.bin" 3)⟩, (packedColumn% "boundary-1400.bin" 4)⟩
def state1404 : State := ⟨⟨(packedColumn% "boundary-1404.bin" 0), (packedColumn% "boundary-1404.bin" 1)⟩, ⟨(packedColumn% "boundary-1404.bin" 2), (packedColumn% "boundary-1404.bin" 3)⟩, (packedColumn% "boundary-1404.bin" 4)⟩
def state1408 : State := ⟨⟨(packedColumn% "boundary-1408.bin" 0), (packedColumn% "boundary-1408.bin" 1)⟩, ⟨(packedColumn% "boundary-1408.bin" 2), (packedColumn% "boundary-1408.bin" 3)⟩, (packedColumn% "boundary-1408.bin" 4)⟩
def initial : State := state1376
def terminal : State := state1408

theorem segment1376To1380 :
    stoppedRun 1376 state1376 4 = some state1380 :=
  stoppedBatch%

theorem prefixTo1380 :
    stoppedRun 1376 initial 4 = some state1380 :=
  segment1376To1380

theorem segment1380To1384 :
    stoppedRun 1380 state1380 4 = some state1384 :=
  stoppedBatch%

theorem prefixTo1384 :
    stoppedRun 1376 initial 8 = some state1384 :=
  stoppedRun_join (start:=1376) (m:=4) (n:=4)
    prefixTo1380 segment1380To1384

theorem segment1384To1388 :
    stoppedRun 1384 state1384 4 = some state1388 :=
  stoppedBatch%

theorem prefixTo1388 :
    stoppedRun 1376 initial 12 = some state1388 :=
  stoppedRun_join (start:=1376) (m:=8) (n:=4)
    prefixTo1384 segment1384To1388

theorem segment1388To1392 :
    stoppedRun 1388 state1388 4 = some state1392 :=
  stoppedBatch%

theorem prefixTo1392 :
    stoppedRun 1376 initial 16 = some state1392 :=
  stoppedRun_join (start:=1376) (m:=12) (n:=4)
    prefixTo1388 segment1388To1392

theorem segment1392To1396 :
    stoppedRun 1392 state1392 4 = some state1396 :=
  stoppedBatch%

theorem prefixTo1396 :
    stoppedRun 1376 initial 20 = some state1396 :=
  stoppedRun_join (start:=1376) (m:=16) (n:=4)
    prefixTo1392 segment1392To1396

theorem segment1396To1400 :
    stoppedRun 1396 state1396 4 = some state1400 :=
  stoppedBatch%

theorem prefixTo1400 :
    stoppedRun 1376 initial 24 = some state1400 :=
  stoppedRun_join (start:=1376) (m:=20) (n:=4)
    prefixTo1396 segment1396To1400

theorem segment1400To1404 :
    stoppedRun 1400 state1400 4 = some state1404 :=
  stoppedBatch%

theorem prefixTo1404 :
    stoppedRun 1376 initial 28 = some state1404 :=
  stoppedRun_join (start:=1376) (m:=24) (n:=4)
    prefixTo1400 segment1400To1404

theorem segment1404To1408 :
    stoppedRun 1404 state1404 4 = some state1408 :=
  stoppedBatch%

theorem prefixTo1408 :
    stoppedRun 1376 initial 32 = some state1408 :=
  stoppedRun_join (start:=1376) (m:=28) (n:=4)
    prefixTo1404 segment1404To1408

theorem checked : stoppedRun 1376 initial 32 = some terminal :=
  prefixTo1408

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1376To1408
