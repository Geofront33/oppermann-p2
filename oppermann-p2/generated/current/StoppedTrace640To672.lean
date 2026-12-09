import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace640To672

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state640 : State := ⟨⟨(packedColumn% "boundary-0640.bin" 0), (packedColumn% "boundary-0640.bin" 1)⟩, ⟨(packedColumn% "boundary-0640.bin" 2), (packedColumn% "boundary-0640.bin" 3)⟩, (packedColumn% "boundary-0640.bin" 4)⟩
def state644 : State := ⟨⟨(packedColumn% "boundary-0644.bin" 0), (packedColumn% "boundary-0644.bin" 1)⟩, ⟨(packedColumn% "boundary-0644.bin" 2), (packedColumn% "boundary-0644.bin" 3)⟩, (packedColumn% "boundary-0644.bin" 4)⟩
def state648 : State := ⟨⟨(packedColumn% "boundary-0648.bin" 0), (packedColumn% "boundary-0648.bin" 1)⟩, ⟨(packedColumn% "boundary-0648.bin" 2), (packedColumn% "boundary-0648.bin" 3)⟩, (packedColumn% "boundary-0648.bin" 4)⟩
def state652 : State := ⟨⟨(packedColumn% "boundary-0652.bin" 0), (packedColumn% "boundary-0652.bin" 1)⟩, ⟨(packedColumn% "boundary-0652.bin" 2), (packedColumn% "boundary-0652.bin" 3)⟩, (packedColumn% "boundary-0652.bin" 4)⟩
def state656 : State := ⟨⟨(packedColumn% "boundary-0656.bin" 0), (packedColumn% "boundary-0656.bin" 1)⟩, ⟨(packedColumn% "boundary-0656.bin" 2), (packedColumn% "boundary-0656.bin" 3)⟩, (packedColumn% "boundary-0656.bin" 4)⟩
def state660 : State := ⟨⟨(packedColumn% "boundary-0660.bin" 0), (packedColumn% "boundary-0660.bin" 1)⟩, ⟨(packedColumn% "boundary-0660.bin" 2), (packedColumn% "boundary-0660.bin" 3)⟩, (packedColumn% "boundary-0660.bin" 4)⟩
def state664 : State := ⟨⟨(packedColumn% "boundary-0664.bin" 0), (packedColumn% "boundary-0664.bin" 1)⟩, ⟨(packedColumn% "boundary-0664.bin" 2), (packedColumn% "boundary-0664.bin" 3)⟩, (packedColumn% "boundary-0664.bin" 4)⟩
def state668 : State := ⟨⟨(packedColumn% "boundary-0668.bin" 0), (packedColumn% "boundary-0668.bin" 1)⟩, ⟨(packedColumn% "boundary-0668.bin" 2), (packedColumn% "boundary-0668.bin" 3)⟩, (packedColumn% "boundary-0668.bin" 4)⟩
def state672 : State := ⟨⟨(packedColumn% "boundary-0672.bin" 0), (packedColumn% "boundary-0672.bin" 1)⟩, ⟨(packedColumn% "boundary-0672.bin" 2), (packedColumn% "boundary-0672.bin" 3)⟩, (packedColumn% "boundary-0672.bin" 4)⟩
def initial : State := state640
def terminal : State := state672

theorem segment640To644 :
    stoppedRun 640 state640 4 = some state644 :=
  stoppedBatch%

theorem prefixTo644 :
    stoppedRun 640 initial 4 = some state644 :=
  segment640To644

theorem segment644To648 :
    stoppedRun 644 state644 4 = some state648 :=
  stoppedBatch%

theorem prefixTo648 :
    stoppedRun 640 initial 8 = some state648 :=
  stoppedRun_join (start:=640) (m:=4) (n:=4)
    prefixTo644 segment644To648

theorem segment648To652 :
    stoppedRun 648 state648 4 = some state652 :=
  stoppedBatch%

theorem prefixTo652 :
    stoppedRun 640 initial 12 = some state652 :=
  stoppedRun_join (start:=640) (m:=8) (n:=4)
    prefixTo648 segment648To652

theorem segment652To656 :
    stoppedRun 652 state652 4 = some state656 :=
  stoppedBatch%

theorem prefixTo656 :
    stoppedRun 640 initial 16 = some state656 :=
  stoppedRun_join (start:=640) (m:=12) (n:=4)
    prefixTo652 segment652To656

theorem segment656To660 :
    stoppedRun 656 state656 4 = some state660 :=
  stoppedBatch%

theorem prefixTo660 :
    stoppedRun 640 initial 20 = some state660 :=
  stoppedRun_join (start:=640) (m:=16) (n:=4)
    prefixTo656 segment656To660

theorem segment660To664 :
    stoppedRun 660 state660 4 = some state664 :=
  stoppedBatch%

theorem prefixTo664 :
    stoppedRun 640 initial 24 = some state664 :=
  stoppedRun_join (start:=640) (m:=20) (n:=4)
    prefixTo660 segment660To664

theorem segment664To668 :
    stoppedRun 664 state664 4 = some state668 :=
  stoppedBatch%

theorem prefixTo668 :
    stoppedRun 640 initial 28 = some state668 :=
  stoppedRun_join (start:=640) (m:=24) (n:=4)
    prefixTo664 segment664To668

theorem segment668To672 :
    stoppedRun 668 state668 4 = some state672 :=
  stoppedBatch%

theorem prefixTo672 :
    stoppedRun 640 initial 32 = some state672 :=
  stoppedRun_join (start:=640) (m:=28) (n:=4)
    prefixTo668 segment668To672

theorem checked : stoppedRun 640 initial 32 = some terminal :=
  prefixTo672

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace640To672
